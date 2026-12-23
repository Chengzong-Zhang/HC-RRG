import Transition.SmallActivitySmoothAdd
import Transition.SmallActivitySmoothMGF
namespace Transition.Smooth
open P8Hardcore Finset Real Local Green Herbst
noncomputable section
open Classical
set_option maxHeartbeats 900000
variable {n d : ℕ} {a K C θ : ℝ} (G : Graph n) (u : Fin n → ℝ)
open Part
variable {B J R : Finset (Fin n)} {i : Fin n} {k : ℕ}

def D (S : Finset (Fin n)) (h : State G → ℝ) := ∑ i ∈ S, siteCost G u h i

theorem D_eq (S : Finset (Fin n)) (h : State G → ℝ) :
    D G u S h = mean (hardCore G u) (death G S h) := by
  simp only [D,siteCost,mean,death,mul_sum]
  rw [sum_comm]

theorem site_birth (hu : ∀ i, 0 < u i) (h : State G → ℝ) (i : Fin n) :
    siteCost G u h i = u i * jump G (hardCore G u) h i := by
  have he := raw_death G u i h
  rw [raw_eq G u hu,raw_eq G u hu] at he
  unfold siteCost jump
  rw [Amp.mean_idx,Amp.mean_idx,mul_left_cancel₀ (partition_pos G u (fun i => (hu i).le)).ne' he]
  unfold mean
  rw [mul_sum]
  refine sum_congr rfl fun X _ => ?_
  dsimp only
  by_cases hx : Available G X i
  · rw [dif_pos hx,birthGradient,dif_pos hx,mul_left_comm (u i)]
  simp [hx,birthGradient]

theorem pi_site (hu : ∀ i, 0 < u i) (B : Finset (Fin n)) (h : State G → ℝ) (i : Fin n) :
    siteCost G u h i = mean (hardCore G u) (fun X => u i * jump G (piR G u B X) h i) := by
  rw [site_birth G u hu]
  have he : mean (hardCore G u) (fun X => jump G (piR G u B X) h i) =
      jump G (hardCore G u) h i := mean_step (fiber_kernel G _ B (hardCore_pos G u hu))
    (fiber_reversible G _ B) (fun Y => (birthGradient G h i Y)^2)
  rw [← he]
  unfold mean
  rw [mul_sum]
  exact sum_congr rfl fun X _ => mul_left_comm _ _ _

theorem D_mono (hu : ∀ i, 0 < u i) (h : State G → ℝ) (hs : J ⊆ B) :
    D G u J h ≤ D G u B h :=
  sum_le_sum_of_subset_of_nonneg hs (fun i _ _ => siteCost_nonneg G u h hu i)

def cut (B : Finset (Fin n)) := Bᶜ.filter (fun i => (Part.N G B i).Nonempty)
def rim (B : Finset (Fin n)) (L : ℕ) :=
  univ.filter (fun i => ∃ j ∈ cut G B, ∃ x ∈ Part.N G B j,
    Close G L i j ∨ Close G L i x)

theorem cut_rim (B : Finset (Fin n)) (L : ℕ) : cut G B ⊆ rim G B L := by
  intro i hi
  obtain ⟨x,hx⟩ := (mem_filter.mp hi).2
  exact mem_filter.mpr ⟨mem_univ _,i,hi,x,hx,Or.inl close_refl⟩

theorem deep_rim (B : Finset (Fin n)) (k : ℕ) :
    Deep G B (B ∩ rim G B (k+2)) (cut G B) k := by
  constructor
  · intro x hx
    obtain ⟨j,hj,hx⟩ := mem_biUnion.mp hx
    exact mem_inter.mpr ⟨(mem_filter.mp hx).1,
      mem_filter.mpr ⟨mem_univ _,j,hj,x,hx,Or.inr close_refl⟩⟩
  intro i hi hn x hx p
  obtain ⟨j,hj,hx⟩ := mem_biUnion.mp hx
  exact le_of_not_ge fun h => hn (mem_inter.mpr ⟨hi,mem_filter.mpr
    ⟨mem_univ _,j,hj,x,hx,Or.inr ⟨p,h⟩⟩⟩)

theorem site_outer (hd : DegreeLE G d) (hu : ∀ i, 0 < u i) (hu' : ∀ i, u i ≤ 1.05)
    (B : Finset (Fin n)) (h : State G → ℝ) (i : Fin n) (hi : i ∈ Bᶜ) :
    siteCost G u (root G u B h) i ≤ siteCost G u h i +
      if i ∈ cut G B then siteCost G u h i + (4*3^d) *
        mean (hardCore G u) (fun X => pen G B (piR G u B X) h i) else 0 := by
  have hn := mem_compl.mp hi
  rw [pi_site G u hu B,pi_site G u hu B h i]
  by_cases hj : i ∈ cut G B
  · rw [if_pos hj,mean,mean,mean,mul_sum,← sum_add_distrib,← sum_add_distrib]
    refine sum_le_sum fun X _ => ?_
    dsimp only
    let μ := piR G u B X
    have hp : 0 ≤ pen G B μ h i := div_nonneg (sq_nonneg _)
      (sum_nonneg fun Y _ => mul_nonneg ((pi_prob G u hu B X).1 Y) (sq_nonneg _))
    have hh : jump G μ (root G u B h) i ≤ 2*jump G μ h i + 2*3^d*pen G B μ h i :=
      jump_near G u hd hu hu' hn h X
    have hv := mul_le_mul_of_nonneg_left hh (hu i).le
    have hw := mul_le_mul_of_nonneg_right (show u i ≤ 2 by linarith [hu' i])
      (mul_nonneg (by positivity : 0 ≤ (2:ℝ)*3^d) hp)
    have hz : u i*jump G μ (root G u B h) i ≤ u i*jump G μ h i +
        (u i*jump G μ h i + 4*3^d*pen G B μ h i) := by linarith only [hv,hw]
    refine (mul_le_mul_of_nonneg_left hz (hardCore_pos G u hu X).le).trans_eq ?_
    unfold μ
    ring
  have he : Part.N G B i = ∅ := not_nonempty_iff_eq_empty.mp
    (fun ha => hj (mem_filter.mpr ⟨hi,ha⟩))
  rw [if_neg hj,add_zero]
  exact sum_le_sum fun X _ => mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (jump_far G u hu hn he h X) (hu i).le) (hardCore_pos G u hu X).le
end
end Transition.Smooth
#print axioms Transition.Smooth.site_outer