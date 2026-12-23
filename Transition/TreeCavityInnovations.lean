import Transition.TreeCavityElimination

/-! Orthogonal innovations under the actual hard-core law on a rooted tree. -/
namespace Transition.Local
noncomputable section
open Classical Finset P8Hardcore

variable {V : Type} [Fintype V] {G : SimpleGraph V}

def cavityInnovation (ht : G.IsTree) (o : V) (r : V → ℝ) (i : V) (X : State G) : ℝ :=
  spin G i X - theta r i * (1 - match cavityParent ht o i with
    | none => 0
    | some j => spin G j X)

omit [Fintype V] in
theorem cavityInnovation_readsOnly {ht : G.IsTree} {o : V} {S : Finset V}
    (hs : ∀ i ∈ S, ∀ j, cavityParent ht o i = some j → j ∈ S)
    (r : V → ℝ) {i : V} (hi : i ∈ S) : ReadsOnly G S (cavityInnovation ht o r i) := by
  intro X Y hXY
  cases hpa : cavityParent ht o i with
  | none => simp [cavityInnovation,hpa,spin_readsOnly G hi X Y hXY]
  | some j =>
    simp [cavityInnovation,hpa,spin_readsOnly G hi X Y hXY,
      spin_readsOnly G (hs i hi j hpa) X Y hXY]

/-- Every pair of distinct residuals of the rooted elimination schedule
is orthogonal, in the unpruned hard-core distribution. -/
theorem RootedLeafSchedule.innovations_orthogonal {ht : G.IsTree} {o : V} {S : Finset V}
    {steps : List (V × V)} (h : RootedLeafSchedule ht o S steps) (u : V → ℝ)
    (hu : ∀ v, 0 ≤ u v) (hs : Supported u S)
    (hc : ∀ i ∈ S, ∀ j, cavityParent ht o i = some j → j ∈ S) :
    ∀ a ∈ S, ∀ b ∈ S, a ≠ b →
      mean (hardCore G u) (fun X => cavityInnovation ht o (scheduleOdds steps u) a X *
        cavityInnovation ht o (scheduleOdds steps u) b X) = 0 := by
  induction h generalizing u with
  | nil =>
    intro a ha b hb hab
    exact (hab ((mem_singleton.mp ha).trans (mem_singleton.mp hb).symm)).elim
  | @cons S i j tail hl hio hdepth hmax htail ih =>
    let v := prune u i j
    let r := scheduleOdds tail v
    let r' := scheduleOdds ((i,j)::tail) u
    have hpa : cavityParent ht o i = some j :=
      (RootedLeafSchedule.cons hl hio hdepth hmax htail).correct_parents hc
        (i,j) (List.mem_cons_self ..)
    have hv : ∀ k, 0 ≤ v k := prune_nonneg u i j hu
    have hvs : Supported v (S.erase i) := prune_supported u i j hs
    have hrest : ∀ k ∈ S.erase i, ∀ p, cavityParent ht o k = some p → p ∈ S.erase i := by
      intro k hk p hp
      have hkS := (mem_erase.mp hk).2
      refine mem_erase.mpr ⟨?_,hc k hkS p hp⟩
      intro hpi
      have hlt := (cavityParent_spec hp).2
      rw [hpi] at hlt
      exact (not_lt_of_ge (hmax k hkS)) hlt
    have hj : i ≠ j := by intro e; subst j; exact (lt_irrefl _) hdepth
    have hfirst (X : State G) : cavityInnovation ht o r' i X = leafInnovation G u i j X := by
      simp [cavityInnovation,leafInnovation,hpa,theta,r',scheduleOdds]
    have hremaining (k : V) (hk : k ≠ i) (X : State G) :
        cavityInnovation ht o r' k X = cavityInnovation ht o r k X := by
      simp [cavityInnovation,theta,r',r,scheduleOdds,Function.update_of_ne hk,v]
    have hcross (b : V) (hb : b ∈ S.erase i) :
        mean (hardCore G u) (fun X => cavityInnovation ht o r' i X *
          cavityInnovation ht o r' b X) = 0 := by
      have hfun : (fun X => cavityInnovation ht o r' i X * cavityInnovation ht o r' b X) =
          fun X => leafInnovation G u i j X * cavityInnovation ht o r b X := by
        funext X
        rw [hfirst,hremaining b (mem_erase.mp hb).1]
      rw [hfun]
      exact leaf_innovation_orthogonal G u hl hj hu hs _ (fun X _ hX =>
        (cavityInnovation_readsOnly hrest r hb).insert_eq G (not_mem_erase i S) X hX)
    intro a ha b hb hab
    change mean (hardCore G u) (fun X => cavityInnovation ht o r' a X *
      cavityInnovation ht o r' b X) = 0
    by_cases hai : a = i
    · subst a
      exact hcross b (mem_erase.mpr ⟨hab.symm,hb⟩)
    by_cases hbi : b = i
    · subst b
      simpa only [mul_comm (cavityInnovation ht o r' i _) (cavityInnovation ht o r' a _)]
        using hcross a (mem_erase.mpr ⟨hai,ha⟩)
    have ha' := mem_erase.mpr ⟨hai,ha⟩
    have hb' := mem_erase.mpr ⟨hbi,hb⟩
    have hfun : (fun X => cavityInnovation ht o r' a X * cavityInnovation ht o r' b X) =
        fun X => cavityInnovation ht o r a X * cavityInnovation ht o r b X := by
      funext X
      rw [hremaining a hai,hremaining b hbi]
    rw [hfun]
    have hreads : ReadsOnly G (S.erase i) (fun X =>
        cavityInnovation ht o r a X * cavityInnovation ht o r b X) := by
      intro X Y hXY
      dsimp only
      rw [cavityInnovation_readsOnly hrest r ha' X Y hXY,
        cavityInnovation_readsOnly hrest r hb' X Y hXY]
    rw [leaf_prune_preserves_test G u hl hu hs _ (fun X _ hX =>
      hreads.insert_eq G (not_mem_erase i S) X hX)]
    exact ih v hv hvs hrest a ha' b hb' hab

private theorem spin_prob_zero (u : V → ℝ) (i : V) (hu : u i = 0) : prob G u i = 0 := by
  unfold prob mean
  apply sum_eq_zero
  intro X _
  by_cases hi : i ∈ X.val
  · have hw : weight G u X = 0 := prod_eq_zero hi hu
    simp [hardCore,hw]
  · simp [spin,hi]

private theorem centered_spin_square (u : V → ℝ) (i : V) (hu : ∀ k, 0 ≤ u k) :
    mean (hardCore G u) (fun X => (spin G i X-prob G u i)^2) =
      prob G u i*(1-prob G u i) := by
  let p := prob G u i
  have he (X : State G) : (spin G i X-p)^2 = (1-2*p)*spin G i X+p^2 := by
    unfold spin
    split <;> ring
  change mean (hardCore G u) (fun X => (spin G i X-p)^2) = p*(1-p)
  simp_rw [he]
  have hsum : (∑ X, hardCore G u X*((1-2*p)*spin G i X+p^2)) = (1-2*p)*p+p^2 := by
    simp only [mul_add,sum_add_distrib,← sum_mul,hardCore_sum G u hu,one_mul]
    change _ = (1-2*p)*(∑ X, hardCore G u X * spin G i X)+p^2
    rw [mul_sum]
    apply congrArg (· + p^2)
    exact sum_congr rfl fun X _ => by ring
  change (∑ X, hardCore G u X*((1-2*p)*spin G i X+p^2)) = _
  rw [hsum]
  ring

def parentOccupancy (ht : G.IsTree) (o : V) (u : V → ℝ) (a : V) : ℝ :=
  match cavityParent ht o a with
  | none => 0
  | some j => prob G u j

/-- In the original law, p_i=q_i(1-p_parent), and the raw innovation
has second moment p_i(1-q_i), with root parent occupation zero. -/
theorem RootedLeafSchedule.innovation_moments {ht : G.IsTree} {o : V} {S : Finset V}
    {steps : List (V × V)} (h : RootedLeafSchedule ht o S steps) (u : V → ℝ)
    (hu : ∀ v, 0 ≤ u v) (hs : Supported u S)
    (hc : ∀ i ∈ S, ∀ j, cavityParent ht o i = some j → j ∈ S) :
    ∀ a ∈ S,
      prob G u a = theta (scheduleOdds steps u) a * (1-parentOccupancy ht o u a) ∧
      mean (hardCore G u) (fun X => (cavityInnovation ht o (scheduleOdds steps u) a X)^2) =
        prob G u a * (1-theta (scheduleOdds steps u) a) := by
  induction h generalizing u with
  | nil =>
    intro a ha
    rw [mem_singleton.mp ha]
    have hlo : Leaf G {o} o o := ⟨mem_singleton_self _, Or.inl rfl,
      fun k hk _ => mem_singleton.mp hk⟩
    have hzero : prob G (prune u o o) o = 0 :=
      spin_prob_zero (prune u o o) o (by simp [prune])
    have hp : prob G u o = theta u o := by
      rw [leaf_prob G u o o hlo hu hs,hzero,sub_zero,mul_one]
    constructor
    · simpa [scheduleOdds,parentOccupancy,cavityParent] using hp
    · simpa [scheduleOdds,cavityInnovation,cavityParent,hp] using centered_spin_square (G:=G) u o hu
  | @cons S i j tail hl hio hdepth hmax htail ih =>
    let v := prune u i j
    let r := scheduleOdds tail v
    let r' := scheduleOdds ((i,j)::tail) u
    have hpa : cavityParent ht o i = some j :=
      (RootedLeafSchedule.cons hl hio hdepth hmax htail).correct_parents hc
        (i,j) (List.mem_cons_self ..)
    have hv : ∀ k, 0 ≤ v k := prune_nonneg u i j hu
    have hvs : Supported v (S.erase i) := prune_supported u i j hs
    have hrest : ∀ k ∈ S.erase i, ∀ p, cavityParent ht o k = some p → p ∈ S.erase i := by
      intro k hk p hp
      have hkS := (mem_erase.mp hk).2
      refine mem_erase.mpr ⟨?_,hc k hkS p hp⟩
      intro hpi
      have hlt := (cavityParent_spec hp).2
      rw [hpi] at hlt
      exact (not_lt_of_ge (hmax k hkS)) hlt
    have hij : i ≠ j := by intro e; subst j; exact (lt_irrefl _) hdepth
    intro a ha
    change prob G u a = theta r' a * (1-parentOccupancy ht o u a) ∧
      mean (hardCore G u) (fun X => (cavityInnovation ht o r' a X)^2) =
        prob G u a * (1-theta r' a)
    by_cases hai : a = i
    · subst a
      have htheta : theta r' i = theta u i := by simp [theta,r',scheduleOdds]
      have hfun : cavityInnovation ht o r' i = leafInnovation G u i j := by
        funext X
        simp [cavityInnovation,leafInnovation,hpa,htheta]
      constructor
      · rw [htheta,parentOccupancy,hpa,leaf_prob G u i j hl hu hs,
          ← leaf_other G u i j hl hu hs hij.symm]
      · rw [htheta,hfun]
        exact leaf_innovation_variance G u hl hij hu hs
    · have ha' := mem_erase.mpr ⟨hai,ha⟩
      have htheta : theta r' a = theta r a := by
        simp [theta,r',r,scheduleOdds,Function.update_of_ne hai,v]
      have hfun : cavityInnovation ht o r' a = cavityInnovation ht o r a := by
        funext X
        simp [cavityInnovation,htheta]
      have hprob : prob G u a = prob G v a := leaf_other G u i j hl hu hs hai
      have hpar : parentOccupancy ht o u a = parentOccupancy ht o v a := by
        unfold parentOccupancy
        cases hpa' : cavityParent ht o a with
        | none => rfl
        | some b =>
          exact leaf_other G u i j hl hu hs (mem_erase.mp (hrest a ha' b hpa')).1
      rw [htheta,hfun,hprob,hpar]
      have htest : ReadsOnly G (S.erase i) (fun X => (cavityInnovation ht o r a X)^2) := by
        intro X Y hXY
        exact congrArg (·^2) (cavityInnovation_readsOnly hrest r ha' X Y hXY)
      rw [leaf_prune_preserves_test G u hl hu hs _ (fun X _ hX =>
        htest.insert_eq G (not_mem_erase i S) X hX)]
      exact ih v hv hvs hrest a ha'

end
end Transition.Local

#print axioms Transition.Local.RootedLeafSchedule.innovations_orthogonal
#print axioms Transition.Local.RootedLeafSchedule.innovation_moments
