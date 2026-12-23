import Transition.SmallActivityBridgeGenProduct
import Transition.RateBandRoot
namespace Transition.Table
noncomputable section
open Classical P8Hardcore Finset Filter MeasureTheory Band TreeLaw SimpleGraph
open scoped Topology
set_option maxHeartbeats 1000000
variable {V : Type} {d : ℕ} {N : V → Fin d → V} {o : V} {T : SimpleGraph V}
  {a : Forward N} {μ : Measure (V → Bool)} {l p q : ℝ}
namespace Env

def star (N : V → Fin d → V) (o : V) := univ.image (N o)

theorem in_star (N : V → Fin d → V) (o : V) (j : Fin d) : N o j ∈ star N o :=
  mem_image_of_mem _ (mem_univ j)

theorem star_ne (hN : TreePorts T N) : o ∉ star N o := by
  intro h
  obtain ⟨j,_,hj⟩ := mem_image.mp h
  exact (hN.adj o j).ne hj.symm

def atRoot (S : Finset V) (o : V) (x : V → Bool) (b : Bool) :=
  event (insert o S) (Function.update x o b)

theorem atRoot_eq {S : Finset V} (ho : o ∉ S) (x : V → Bool) (b : Bool) :
    atRoot S o x b = {s | s o = b} ∩ event S x := by
  rw [atRoot,event_update _ _ _ _ ho]
  ext
  exact and_comm

theorem star_product (h : Markov T N a μ l p q) (o : V) (x : V → Bool) (b : Bool) :
    μ.real (atRoot (star N o) o x b) = μ.real {s | s o = b} *
      ∏ i, (if x (N o i) then (if b then 0 else q) else 1-(if b then 0 else q)) := by
  let E (i) := {s : V → Bool | s (N o i) = x (N o i)}
  let P (i) (D : Set (V → Bool)) := Outside D (Side a o i) ∧ ∀ s ∈ D, s o = b
  have hs := treeShape_of_isAcyclic h.ports a h.tree.2
  have he : event (star N o) x = {s | ∀ i ∈ univ, s ∈ E i} := by
    ext s
    simp only [event,Set.mem_setOf_eq,E,Subtype.forall,mem_univ,true_implies]
    refine ⟨fun h i => h _ (in_star N o i),fun h v hv => ?_⟩
    obtain ⟨i,_,rfl⟩ := mem_image.mp hv
    exact h _
  rw [atRoot_eq (star_ne h.ports),he]
  refine inter_product μ P E _ (fun i A hA => h.child o i A b _ hA.1 hA.2) ?_ _ _
    (fun j _ => ⟨Outside.bit (parent_out hs o j) b,fun _ h => h⟩)
  intro i j hij A hA
  have hne := Set.disjoint_left.mp (side_disjoint hs o hij) (child_in a o i)
  exact ⟨hA.1.inter (Outside.bit hne _),fun _ h => hA.2 _ h.1⟩

theorem base_balance [IsProbabilityMeasure μ] (hd : 0 < d) (hN : TreePorts T N)
    (hT : T.IsTree) (hl : 0 < l) (hm : TreeMarkovLaw T d μ l) (o : V) (x : V → Bool) :
    μ.real (atRoot (star N o) o x true) =
      (if available N o x then l else 0) * μ.real (atRoot (star N o) o x false) := by
  obtain ⟨a⟩ := hN.forward
  obtain ⟨p,q,hp,h⟩ := markov_model hd hN hT hl hm a
  rw [star_product h,star_product h]
  by_cases ha : available N o x
  · have hh : μ.real {s | s o = false} = 1-p := by
      have hm : MeasurableSet {ω : V → Bool | ω o = true} :=
        (measurable_pi_apply o) (measurableSet_singleton _)
      rw [show {s : V → Bool | s o = false} = {s | s o = true}ᶜ by ext;simp,
        measureReal_compl hm,measureReal_univ_eq_one,h.marginal]
    have he := h.fix
    rw [mul_assoc,← pow_succ,Nat.sub_add_cancel hd] at he
    have hq := h.pos
    simp [ha,show ∀ i, x (N o i) = false from ha,h.marginal,hh,hp]
    rw [← mul_assoc, mul_right_comm l, he]
    field_simp
    <;> ring
  simp only [if_neg ha,zero_mul]
  unfold available at ha
  push_neg at ha
  obtain ⟨i,hi⟩ := ha
  apply mul_eq_zero_of_right
  exact prod_eq_zero (mem_univ i) (by cases hx : x (N o i) <;> simp_all)

theorem step_balance (hm : TreeMarkovLaw T d μ l) {u w : V} (ha : T.Adj w u)
    {S : Finset V} (hw : w ∈ S) (hu : u ≠ o) (hwo : w ≠ o)
    (hs : ∀ z ∈ insert o S, ∀ p : T.Walk u z, ¬(Walk.cons ha p).IsPath)
    (x : V → Bool) (r : ℝ)
    (he : μ.real (atRoot S o x true) = r * μ.real (atRoot S o x false)) :
    μ.real (atRoot (insert u S) o x true) = r * μ.real (atRoot (insert u S) o x false) := by
  obtain ⟨q,_,_,_,h⟩ := hm
  have hh (b : Bool) : μ.real (atRoot (insert u S) o x b) =
      μ.real (atRoot S o x b) * (if x u then (if x w then 0 else q/(1-q))
        else 1-(if x w then 0 else q/(1-q))) := by
    rw [atRoot,insert_comm,event_insert]
    have h' := (h w).2 u ha _ (mem_insert_of_mem hw) hs
      (fun j => Function.update x o b j.val) (Function.update x o b u)
    simp only [Function.update_of_ne hu,Function.update_of_ne hwo] at h' ⊢
    exact h'
  rw [hh,hh,he,mul_assoc]

variable [IsProbabilityMeasure μ]

theorem split_balance {S : Finset V} {w : V} (hw : w ∉ S) (hwo : w ≠ o)
    (hs : star N o ⊆ S) (x : V → Bool)
    (hh : ∀ y, μ.real (atRoot (insert w S) o y true) =
      (if available N o y then l else 0)*μ.real (atRoot (insert w S) o y false)) :
    μ.real (atRoot S o x true) = (if available N o x then l else 0)*μ.real (atRoot S o x false) := by
  have he (b : Bool) : μ.real (atRoot S o x b) =
      μ.real (atRoot (insert w S) o (Function.update x w true) b) +
      μ.real (atRoot (insert w S) o (Function.update x w false) b) := by
    simp only [atRoot,insert_comm o w,Function.update_comm hwo]
    exact event_split (insert o S) w (Function.update x o b) (by simp [hw,hwo])
  have hc (b : Bool) : available N o (Function.update x w b) = available N o x := by
    apply propext
    exact forall_congr' fun j => by
      rw [Function.update_of_ne (show N o j ≠ w from fun h => hw (h ▸ hs (in_star N o j)))]
  rw [he,he,hh,hh,hc,hc,mul_add]

theorem outside_deeper (hN : TreePorts T N) (ht : T.IsTree) {z : V}
    (hn : z ≠ o) (hz : z ∉ star N o) : 1 < depth ht o z := by
  obtain ⟨w,ha,hw,_⟩ := leaf_side ht o z hn
  have hw' : w ≠ o := by
    rintro rfl
    obtain ⟨i,rfl⟩ := hN.complete _ _ ha
    exact hz (in_star _ _ _)
  obtain ⟨_,_,hw'',_⟩ := leaf_side ht o w hw'
  omega

theorem balance (hd : 0 < d) (hN : TreePorts T N) (ht : T.IsTree)
    (hl : 0 < l) (hm : TreeMarkovLaw T d μ l) (o : V)
    (S : Finset V) (hs : star N o ⊆ S) (ho : o ∉ S) (x : V → Bool) :
    μ.real (atRoot S o x true) =
      (if available N o x then l else 0) * μ.real (atRoot S o x false) := by
  induction hn : (∑ v ∈ S, depth ht o v) using Nat.strong_induction_on generalizing S x with
  | h n ih =>
    by_cases he : S ⊆ star N o
    · rw [Subset.antisymm he hs]
      exact base_balance hd hN ht hl hm o x
    obtain ⟨z,hz,hz'⟩ := not_subset.mp he
    obtain ⟨u,hu,hmax⟩ := exists_max_image S (depth ht o) ⟨z,hz⟩
    have hu' : u ≠ o := fun h => ho (h ▸ hu)
    have h₂ := (outside_deeper hN ht (show z ≠ o from fun h => ho (h ▸ hz)) hz').trans_le (hmax z hz)
    have h₃ : u ∉ star N o := by
      intro h
      obtain ⟨i,_,rfl⟩ := mem_image.mp h
      have hh := depth_eq ht (show (Walk.cons (hN.adj o i).symm Walk.nil).IsPath from by
        rw [Walk.cons_isPath_iff];simp [(hN.adj o i).ne.symm])
      simp only [Walk.length_cons,Walk.length_nil] at hh
      omega
    obtain ⟨w,ha,hw,hside⟩ := leaf_side ht o u hu'
    have hwo : w ≠ o := by
      rintro rfl
      obtain ⟨i,rfl⟩ := hN.complete _ _ ha
      exact h₃ (in_star _ _ _)
    let A := S.erase u
    have hAs : star N o ⊆ A := fun v hv => mem_erase.mpr ⟨fun h => h₃ (h ▸ hv),hs hv⟩
    have hAo : o ∉ A := fun h => ho (mem_erase.mp h).2
    have hE : insert u A = S := insert_erase hu
    have hr : (∑ v ∈ S, depth ht o v) = (∑ v ∈ A, depth ht o v) + depth ht o u :=
      (sum_erase_add _ _ hu).symm
    have hside' (v) (hv : v ∈ insert o A) : ∀ p : T.Walk u v, ¬(Walk.cons ha p).IsPath := by
      rcases mem_insert.mp hv with rfl|hh
      · have h₀ : depth ht v v = 0 := depth_eq ht (Walk.IsPath.nil : (Walk.nil : T.Walk v v).IsPath)
        exact hside _ hu'.symm (by omega)
      exact hside v (mem_erase.mp hh).1 (hmax v (mem_erase.mp hh).2)
    by_cases h : w ∈ A
    · rw [← hE]
      exact step_balance hm ha h hu' hwo hside' x _ (ih (∑ v ∈ A, depth ht o v) (by omega) A hAs hAo x rfl)
    have hws : w ∉ S := fun h' => h (mem_erase.mpr ⟨ha.ne,h'⟩)
    have hA : (∑ v ∈ insert w A, depth ht o v) < n := by rw [sum_insert h];omega
    refine split_balance hws hwo hs x fun y => ?_
    rw [← hE,insert_comm w u]
    refine step_balance hm ha (mem_insert_self w A) hu' hwo ?_ y _
      (ih _ hA _ (Subset.trans hAs (subset_insert _ _)) (by simp [hAo,Ne.symm hwo]) y rfl)
    intro v hv
    rw [insert_comm] at hv
    rcases mem_insert.mp hv with rfl|hh
    · exact hside _ ha.ne hw.le
    exact hside' _ hh
end Env
end
end Transition.Table
#print axioms Transition.Table.Env.balance