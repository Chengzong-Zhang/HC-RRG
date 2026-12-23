import Transition.Clock
namespace Transition
open P8Hardcore Finset
noncomputable section
open Classical

section
variable {V : Type} [Fintype V] (G : SimpleGraph V) (z : ℝ)

def literalMass (X : State G) :=
  z^X.val.card / ∑ Y : State G, z^Y.val.card

theorem literal_law : literalMass G z = hardCore G (fun _ => z) := by
  funext X
  simp [literalMass, hardCore,weight,partition]

def literalSite (v : V) (X Y : State G) : ℝ :=
  if h : G.IsIndepSet (↑(insert v X.val : Finset V) : Set V) then
    let A : State G := ⟨insert v X.val,h⟩
    let D := eraseState G X v
    let μ := literalMass G z
    (if Y = A then μ A / (μ A + μ D) else 0) +
    (if Y = D then μ D / (μ A + μ D) else 0)
  else if Y = X then 1 else 0

theorem literal_site_eq (hz : 0 < z) (v : V) (X Y : State G) :
    literalSite G z v X Y = siteKernel G (fun _ => z) v X Y := by
  let D := eraseState G X v
  have hv : v ∉ D.val := by simp [D,eraseState]
  have he : insert v D.val = insert v X.val := by
    ext u
    by_cases hu : u = v <;> simp [D,eraseState,hu]
  have hf : siteFiber G v X = siteFiber G v D := (siteFiber_erase G v X).symm
  unfold literalSite siteKernel
  rw [hf, siteFiber_shape G v D hv,literal_law]
  by_cases h : G.IsIndepSet (↑(insert v X.val : Finset V) : Set V)
  · have ha : Available G D v := ⟨hv,by rw [he]; exact h⟩
    rw [dif_pos h,dif_pos ha]
    let A : State G := ⟨insert v X.val,h⟩
    have eq : insertState G D v ha = A := Subtype.ext he
    have hne : D ≠ A := by
      intro hd
      apply hv
      rw [hd]
      exact mem_insert_self _ _
    rw [eq, sum_insert (show D ∉ ({A} : Finset (State G)) by simpa using hne),
      sum_singleton,add_comm (hardCore G (fun _ => z) D)]
    by_cases hY : Y = A
    · subst Y
      simp [A,D,show (⟨insert v X.val,h⟩ : State G) ≠ eraseState G X v from hne.symm]
    by_cases hD : Y = D
    · subst Y
      simp [D,A,show eraseState G X v ≠ (⟨insert v X.val,h⟩ : State G) from hne]
    · simp [hY,hD,show Y ≠ (⟨insert v X.val,h⟩ : State G) from hY,
        show Y ≠ eraseState G X v from hD]
  · have ha : ¬ Available G D v := fun ha => h (by rw [← he]; exact ha.2)
    rw [dif_neg h,dif_neg ha]
    have hx : v ∉ X.val := by
      intro hv'
      apply h
      rw [insert_eq_of_mem hv']
      exact X.property
    have hd : D = X := eraseState_of_absent G v X hx
    rw [hd,sum_singleton]
    by_cases hy : Y = X
    · subst Y
      simp [(hardCore_pos G (fun _ => z) (fun _ => hz) X).ne']
    · simp [hy]

theorem literal_kernel (hz : 0 < z) (X Y : State G) :
    (∑ v, literalSite G z v X Y) / Fintype.card V = heatBath G z X Y := by
  simp only [heatBath,if_neg hz.ne',literal_site_eq G z hz]
end

section
variable {S : Type} [Fintype S] {P : S → S → ℝ} {μ : S → ℝ}

theorem tv_contract (hk : IsKernel P) (q p : S → ℝ) :
    totalVariation (evolve P q) (evolve P p) ≤ totalVariation q p := by
  unfold totalVariation evolve
  apply div_le_div_of_nonneg_right _ (by norm_num)
  simp only [← sum_sub_distrib,← sub_mul]
  calc
    _ ≤ ∑ y, ∑ x, |(q x - p x) * P x y| :=
      sum_le_sum fun y _ => abs_sum_le_sum_abs _ _
    _ = _ := by
      rw [sum_comm]
      simp only [abs_mul,abs_of_nonneg (hk.1 _ _),← mul_sum,hk.2,mul_one]

theorem tv_time (hk : IsKernel P) (hs : evolve P μ = μ) (q : S → ℝ) :
    Antitone (fun t : ℕ => totalVariation ((evolve P)^[t] q) μ) := by
  apply antitone_nat_of_succ_le
  intro i
  have ht := tv_contract hk ((evolve P)^[i] q) μ
  rw [hs] at ht
  simpa only [Function.iterate_succ_apply'] using ht

theorem worst_hit_iff (hk : IsKernel P) (hs : evolve P μ = μ) (ε : ℝ) (T : ℕ) :
    Hit μ P ε T ↔ ∀ X, ∃ t ≤ T, totalVariation ((evolve P)^[t] (pointMass X)) μ ≤ ε :=
  ⟨fun h X => ⟨T,le_rfl,h X⟩,fun h X => by
    obtain ⟨t,ht,he⟩ := h X
    exact (tv_time hk hs (pointMass X) ht).trans he⟩
end
end
end Transition
