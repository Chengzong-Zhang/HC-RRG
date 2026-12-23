import Transition.SmallActivityCumulant
import Transition.SmallActivityAtom
namespace Transition.Local
open P8Hardcore Finset Real
noncomputable section
open Classical
set_option maxHeartbeats 750000
variable {S I : Type} [Fintype S] {μ f : S → ℝ} {c : ℝ}

theorem entropy_nonunit (hp : IsProbability μ) (hf : ∀ x, 0 ≤ f x)
    (hm : 0 < mean μ f) (Y : S → ℝ) :
    mean μ (fun x => f x * Y x) - mean μ f * log (finiteMGF μ Y 1) ≤ phiEnt μ f := by
  let m := mean μ f
  have hm' : 0 < m := hm
  let g (x) := f x / m
  have hg : mean μ g = 1 := by
    simp only [g,mean,← mul_div_assoc,← sum_div]
    exact div_self hm.ne'
  have h := entropy_variational hp g Y (fun x => div_nonneg (hf x) hm'.le) hg
  rw [Small.finiteEntropy,hg,show Small.mulLog 1 = 0 from by simp [Small.mulLog],sub_zero] at h
  have hcost (x : S) : m * (μ x * (Small.mulLog ∘ g) x) =
      μ x * (f x * log (f x)) - μ x * f x * log m := by
    rcases (hf x).eq_or_lt with h0|h0
    · simp [g,Small.mulLog,← h0]
    simp only [Function.comp_apply,Small.mulLog,g,log_div h0.ne' hm'.ne']
    field_simp
    ring
  have de : m * mean μ (Small.mulLog ∘ g) = phiEnt μ f := by
    rw [mean,mul_sum]
    rw [sum_congr rfl (fun x _ => hcost x), sum_sub_distrib, ← sum_mul]
    rfl
  have he : m * mean μ (fun x => g x * Y x) = mean μ (fun x => f x * Y x) := by
    rw [mean,mul_sum,mean]
    exact sum_congr rfl fun x _ => by dsimp [g]; field_simp
  have hb := mul_le_mul_of_nonneg_left h hm'.le
  rw [de,mul_sub,he] at hb
  simpa only [finiteMGF,one_mul,mean] using hb

def signal (B : Finset I) (g : I → S → ℝ) (c m : ℝ) (x : S) :=
  (∑ i ∈ B, g i x) / (c*m)

theorem signal_pair (B : Finset I) (g : I → S → ℝ)
    (he : ∀ i ∈ B, mean μ (g i) = mean μ f)
    (hr : ∀ i ∈ B, mean μ (fun x => f x * g i x) = normSq μ (g i))
    (hp : IsProbability μ) (c : ℝ) :
    let Y := signal B g c (mean μ f)
    mean μ (fun x => f x * Y x) - mean μ f * mean μ Y =
      (∑ i ∈ B, variance μ (g i)) / (c * mean μ f) := by
  let m := mean μ f
  have var (i) (hi : i ∈ B) : variance μ (g i) =
      mean μ (fun x => f x * g i x) - m * mean μ (g i) := by
    rw [Small.center_norm hp,he i hi,hr i hi,pow_two]
  change mean μ _ - m * mean μ _ = _
  rw [sum_congr rfl var,sum_sub_distrib,← mul_sum]
  have hx (a : S → ℝ) : mean μ (fun x => a x * signal B g c m x) =
      (∑ i ∈ B, mean μ (fun x => a x * g i x)) / (c*m) := by
    simp only [mean,signal,← mul_div_assoc,← sum_div,mul_sum]
    rw [sum_comm]
  have hy : mean μ (signal B g c m) = (∑ i ∈ B, mean μ (g i)) / (c*m) := by
    simp only [mean,signal,← mul_div_assoc,← sum_div,mul_sum]
    rw [sum_comm]
  rw [hx,hy,sub_div,mul_div_assoc]

theorem entropic_independence (B : Finset I) (g : I → S → ℝ)
    (hp : IsProbability μ) (hf : ∀ x, 0 ≤ f x) (hm : 0 < mean μ f)
    (hg : ∀ i ∈ B, ∀ x, 0 ≤ g i x)
    (he : ∀ i ∈ B, mean μ (g i) = mean μ f)
    (hr : ∀ i ∈ B, mean μ (fun x => f x * g i x) = normSq μ (g i))
    (hc : 0 < c)
    (hv : let Y := signal B g c (mean μ f)
          ∀ t ∈ Set.Icc (0:ℝ) 1, variance (tiltedLaw μ Y t) Y ≤
            (∑ i ∈ B, variance μ (g i)) / (c * (mean μ f)^2)) :
    (∑ i ∈ B, phiEnt μ (g i)) ≤ 2*c * phiEnt μ f := by
  let m := mean μ f
  let Y := signal B g c m
  let D := ∑ i ∈ B, variance μ (g i)
  have hm' : 0 < m := hm
  have h1 := entropy_nonunit hp hf hm Y
  have h2 := finiteLogMGF_le_of_tilted_variance hp Y (D/(c*m^2)/2)
    (fun t ht => by rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]; exact hv t ht)
  have h3 := signal_pair B g he hr hp c
  change mean μ (fun x => f x * Y x) - m * mean μ Y = D / (c*m) at h3
  have hs : D / (2*c*m) ≤ phiEnt μ f := by
    have hc' : m * (D/(c*m^2)/2) = D/(2*c*m) := by field_simp; ring
    have h2' := mul_le_mul_of_nonneg_left h2 hm'.le
    rw [mul_add,hc'] at h2'
    rw [show D / (c*m) = 2*(D / (2*c*m)) by field_simp; ring] at h3
    change mean μ (fun x => f x * Y x) - m * _ ≤ _ at h1
    linarith only [h1,h2',h3]
  have hd := (div_le_iff₀ (by positivity : 0 < 2*c*m)).mp hs
  have hsum : m * (∑ i ∈ B, phiEnt μ (g i)) ≤ D := by
    rw [mul_sum]
    apply sum_le_sum
    intro i hi
    have e := entropy_chi hp (hg i hi) ((he i hi).symm ▸ hm)
    rw [he i hi] at e
    exact e
  apply le_of_mul_le_mul_left _ hm'
  exact hsum.trans (hd.trans_eq (by ring))
end
end Transition.Local
#print axioms Transition.Local.entropic_independence
