import Transition.EscapeFixed
import Transition.RelaxedNet

namespace Transition.EscapeMarks
noncomputable section
open Real Finset Classical
variable {n d : ℕ}

def grid (d : ℕ) :=
  (Relaxed.mesh (d^3) (21/41)).image fun t => min (21/41) (t+1/((d^3:ℕ):ℝ))

theorem grid_bounds (r : BirthDegree d) {θ : ℝ} (ht : θ ∈ grid d) :
    0 ≤ θ ∧ θ ≤ 21/41 := by
  obtain ⟨t,hh,rfl⟩ := mem_image.mp ht
  have h := Relaxed.mesh_bounds (pow_pos r.hd _) (by norm_num) hh
  exact ⟨le_min (by norm_num) (add_nonneg h.1 (by positivity)),min_le_left _ _⟩

theorem grid_cover (r : BirthDegree d) {θ : ℝ} (ht : 0 ≤ θ) (hu : θ ≤ 21/41) :
    ∃ t ∈ grid d, θ ≤ t ∧ (t-θ)*(2*L d) ≤ z d := by
  obtain ⟨t,hh,ht'⟩ := Relaxed.mesh_cover (pow_pos r.hd 3) ht hu
  obtain ⟨hl,hb⟩ := abs_le.mp ht'
  refine ⟨_,mem_image.mpr ⟨t,hh,rfl⟩,le_min hu (by linarith),?_⟩
  have hd := r.hd
  have hd' : 1 ≤ (d:ℝ) := by exact_mod_cast hd
  have hL : 1 ≤ L d := by linarith [r.hL]
  have h₁ : 1/((d^3:ℕ):ℝ) ≤ 1/(d:ℝ) := by
    rw [Nat.cast_pow]
    exact one_div_le_one_div_of_le (by positivity) (le_self_pow₀ hd' (by norm_num))
  have h₂ : min (21/41) (t+1/((d^3:ℕ):ℝ))-θ ≤ 2/(d:ℝ) := by
    refine le_trans (sub_le_sub (min_le_right _ _) le_rfl) ?_
    rw [show (2:ℝ)/d = 2*(1/(d:ℝ)) by ring]
    linarith only [h₁,hl]
  refine (mul_le_mul_of_nonneg_right h₂ (by linarith : 0 ≤ 2*L d)).trans
    (le_trans ?_ r.free)
  rw [div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right (by nlinarith only [hL]) (Nat.cast_nonneg _)

def region (n d : ℕ) := ((univ : Finset (Fin n)).powerset).filter
    fun A => (A.card:ℝ) ≤ 2*L d*N n d

theorem region_bound (r : BirthDegree d) (n : ℕ) :
    ((region n d).card:ℝ) ≤ exp (3*L d^2*N n d) := by
  have hl : 1 ≤ L d := by linarith [r.hL]
  have hd := r.hd
  have hl₀ : 0 ≤ L d := by linarith
  have hN : 0 ≤ N n d := by unfold N; positivity
  let x := exp (-L d)
  have hx : 0 ≤ x := exp_nonneg _
  have he : (n:ℝ)*x = N n d := by
    unfold x N
    rw [exp_neg,L,exp_log (by positivity),div_eq_mul_inv]
  have hm : ((region n d).card:ℝ)*exp (-(2*L d^2*N n d)) ≤ exp (N n d) := by
    rw [← nsmul_eq_mul,← sum_const]
    calc
      _ ≤ ∑ A ∈ region n d, x^A.card := by
        refine sum_le_sum fun A hA => ?_
        unfold x
        rw [← exp_nat_mul,exp_le_exp]
        linarith only [mul_le_mul_of_nonneg_right (mem_filter.mp hA).2 hl₀]
      _ ≤ ∑ A ∈ (univ : Finset (Fin n)).powerset, x^A.card :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => by positivity
      _ = (1+x)^n := by
        simpa using (prod_one_add (f:=fun _ => x) (univ : Finset (Fin n))).symm
      _ ≤ exp x ^ n := pow_le_pow_left₀ (by positivity) (by linarith [add_one_le_exp x]) _
      _ = _ := by rw [← exp_nat_mul,he]
  rw [exp_neg,← div_eq_mul_inv,div_le_iff₀ (exp_pos _),← exp_add] at hm
  refine hm.trans (exp_le_exp.mpr ?_)
  linarith only [mul_le_mul_of_nonneg_right (one_le_pow₀ hl (n:=2)) hN]

end
end Transition.EscapeMarks
#print axioms Transition.EscapeMarks.grid_cover
#print axioms Transition.EscapeMarks.region_bound
