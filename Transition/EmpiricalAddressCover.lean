import Transition.EmpiricalRegularTree
import Transition.RateTreeGeometryPaths
import Transition.RateCoverMean
import Mathlib.Probability.UniformOn

namespace Transition.Empirical.Address
open Classical P8Hardcore Band SimpleGraph MeasureTheory ProbabilityTheory Filter
noncomputable section

variable {n q : ℕ} {G : Graph n} {N : Fin n → Fin (q+1) → Fin n}

private def label : Fin q ≃ Fin ((q+1)-1) := finCongr (Nat.succ_sub_one q).symm

def edge (a : Forward N) (v : Fin n) (i : Fin (q+1)) :
    List (Fin q) → Fin n × Fin (q+1)
  | [] => (v,i)
  | j :: L =>
    let (u,k) := edge a v i L
    (N u k,a.next u k (label j))

def project (a : Forward N) (v : Fin n) : Address q → Fin n
  | root => v
  | branch i L => let (u,k) := edge a v i L; N u k

private theorem next_points (hN : TreePorts G N) (a : Forward N) (u : Fin n) (k : Fin (q+1)) :
    let f := Fin.cases u (fun j : Fin q => N (N u k) (a.next u k (label j)))
    Function.Injective f ∧ (∀ j, G.Adj (N u k) (f j)) ∧
      ∀ w, G.Adj (N u k) w → ∃ j, f j = w := by
  intro f
  refine ⟨?_,?_,?_⟩
  · intro i j
    refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j
    · exact fun _ => rfl
    · exact fun h => (a.away u k (label j) h.symm).elim
    · exact fun h => (a.away u k (label i) h).elim
    · exact fun h => congrArg Fin.succ (label.injective (a.inj u k (hN.inj _ h)))
  · intro j
    refine Fin.cases (hN.adj u k).symm (fun j => hN.adj _ _) j
  · intro w hw
    by_cases he : w = u
    · exact ⟨0,he.symm⟩
    · obtain ⟨j,rfl⟩ := hN.complete _ _ hw
      obtain ⟨j',h⟩ := a.onto u k j he
      exact ⟨(label.symm j').succ,by simp only [f,Fin.cases_succ,Equiv.apply_symm_apply,h]⟩

theorem project_cover (hN : TreePorts G N) (a : Forward N) (v : Fin n) :
    Covers (neighbor (q := q)) G (project a v) := by
  have hbranch (i : Fin (q+1)) (L : List (Fin q)) :
      let (u,k) := edge a v i L
      (fun j => project a v (neighbor (branch i L) j)) =
        Fin.cases u (fun j => N (N u k) (a.next u k (label j))) := by
    cases L with
    | nil =>
      funext j
      exact Fin.cases rfl (fun _ => rfl) j
    | cons t L =>
      cases h : edge a v i L with
      | mk u k =>
        simp only [edge,h]
        funext j
        refine Fin.cases ?_ (fun j => ?_) j <;> simp [neighbor,project,edge,h]
  have hstar (w : Address q) :
      Function.Injective (fun j => project a v (neighbor w j)) ∧
      (∀ j, G.Adj (project a v w) (project a v (neighbor w j))) ∧
      ∀ u, G.Adj (project a v w) u → ∃ j, project a v (neighbor w j) = u := by
    cases w with
    | root => exact ⟨hN.inj v,hN.adj v,hN.complete v⟩
    | branch i L =>
      cases hp : edge a v i L with
      | mk u k =>
        have he := hbranch i L
        rw [hp] at he
        have hcur : project a v (branch i L) = N u k := by simp [project,hp]
        rw [he,hcur]
        simp_rw [congrFun he]
        exact next_points hN a u k
  exact ⟨neighbor_injective,fun w => (hstar w).1,fun w => (hstar w).2.1,fun w => (hstar w).2.2⟩

/-- Uniform rooting with a fixed choice of the forward bijections gives a
random covering of the canonical regular tree for every finite configuration. -/
def randomCover (hN : TreePorts G N) (a : Forward N) (hn : 0 < n) (s : Fin n → Bool) :
    RandomCover (neighbor (q := q)) root G s := by
  letI : MeasurableSpace (Fin n) := ⊤
  letI : MeasurableSingletonClass (Fin n) := ⟨fun _ => trivial⟩
  let μ : Measure (Fin n) := uniformOn Set.univ
  have hμ : IsProbabilityMeasure μ :=
    uniformOn_isProbabilityMeasure Set.finite_univ ⟨⟨0,hn⟩,Set.mem_univ _⟩
  refine ⟨Fin n,⊤,μ,hμ,project a,Eventually.of_forall (project_cover hN a),
    fun _ => trivial,?_,fun _ _ => trivial⟩
  intro v
  change (uniformOn Set.univ ({v} : Set (Fin n))).toReal = 1/n
  rw [uniformOn_univ,Measure.count_singleton,Fintype.card_fin,ENNReal.toReal_div]
  simp

end
end Transition.Empirical.Address

#print axioms Transition.Empirical.Address.project_cover
#print axioms Transition.Empirical.Address.randomCover
