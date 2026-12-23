import Transition.EscapeUnion
import Transition.EscapeInterpolate
import Transition.EscapeGraph
import Transition.RelaxedAvoidance
import Transition.Implications

namespace Transition.EscapeMarks
noncomputable section
open Real Finset Classical Filter
variable {n d : ℕ} (G : P8Hardcore.Graph n) (S B : Finset (Fin n))

def uniformTests (d n : ℕ) (G : P8Hardcore.Graph n) : Prop :=
  ∀ S B : Finset (Fin n), Eligible S B d →
  G.IsIndepSet (S : Set (Fin n)) → G.IsIndepSet (B : Set (Fin n)) →
  ∀ D : Test d, ∀ θ : ℝ, 0 ≤ θ → θ ≤ 21/41 →
    (n:ℝ)*exp (-(B.card:ℝ)/N n d)*exp (-θ*((classSet G S B 0).card/N n d)) *
      (raw D (profile G S B d θ)-eps d) ≤ graphBirth G S B D θ

theorem grid_witness (r : BirthDegree d) (p : SimpleFunctionPairing n d)
    (hf : ¬uniformTests d n (graphOfPairing p).val) : gridFail d n p.val := by
  unfold uniformTests at hf
  push_neg at hf
  obtain ⟨S,B,e,hS,hB,D,θ,hθ,ht,hf⟩ := hf
  have hn : 0 < n := by
    by_contra! h
    have hz : (n:ℝ) = 0 := by exact_mod_cast (Nat.eq_zero_of_le_zero h)
    rw [hz,zero_mul,zero_mul,zero_mul,← birth_pairing] at hf
    exact (not_lt_of_ge (birth_nonneg S B p.val D hθ (by linarith))) hf
  by_contra hbad
  have hgrid (t : ℝ) (h : t ∈ grid d) : ¬pointFail S B D t p.val := by
    intro h'
    have hl : 0 ≤ L d := by linarith [r.hL]
    have hm : 0 ≤ N n d := by unfold N; positivity
    exact hbad ⟨t,h,D,mem_univ _,S,mem_filter.mpr
      ⟨mem_powerset.mpr (subset_univ _),e.hS⟩,B,mem_filter.mpr
      ⟨mem_powerset.mpr (subset_univ _),e.hB.trans
        (mul_le_mul_of_nonneg_right (by linarith) hm)⟩,
      e,(noInternalPairs_graph p S).mpr hS,(noInternalPairs_graph p B).mpr hB,h'⟩
  have h := interpolate S B p.val r hn e.hS D hgrid hθ ht
  unfold target at h
  rw [birth_pairing,star_pairing,← class_zero] at h
  exact (not_lt_of_ge h) hf

theorem uniform_whp (r : BirthDegree d) : P8Hardcore.WithHighProbabilityDegree d (uniformTests d) :=
  function_pairing_whp d _ (gridFail d) (fun _ p => grid_witness r p)
    (fun _ hε => (grid_negligible r hε).mono fun _ h _ => h)

theorem scale_ceiling (r : BirthDegree d) {s : ℝ} (hs : Scale d s) :
    s+zeta d/(2*L d) ≤ 2*L d := by
  have hd := r.hd
  have hl : 1 ≤ L d := by linarith [r.hL]
  have ht := (scale_sandwich hd r.hL hs).1
  have hs' : 2 ≤ log s := by
    rw [le_log_iff_exp_le hs.1]
    have he : exp 2 ≤ 3^2 := by
      rw [show (2:ℝ) = (2:ℕ)*1 by norm_num,exp_nat_mul]
      exact pow_le_pow_left₀ (exp_nonneg _) (by linarith [exp_one_lt_d9]) _
    linarith [r.hL]
  have hz : zeta d ≤ 1 := by
    exact rpow_le_one_of_one_le_of_nonpos
      (one_le_mul_of_one_le_of_one_le (by exact_mod_cast hd) hl) (by norm_num)
  have ha : zeta d/(2*L d) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
  linarith only [ha,hs',(scale_eq hd hs.1).mp hs]

def BirthInequality (d : ℕ) (w : ℝ) (T : Fin n → ℝ) (Tstar : ℝ) : Prop :=
  let θ := w/(1+w)
  let a := (B.card:ℝ)/N n d
  let x := (classSet G S B 0).card/N n d
  w/N n d * (∑ v ∈ candidates G S true B,
    (1-θ)^((classSet G S B 0).filter (fun u => G.Adj v u)).card * T v) ≥
      d*w*exp (-a-θ*x)*(Tstar-(d:ℝ)^(-0.202:ℝ))

theorem uniform_inst (r : BirthDegree d) (hn : 0 < n) (h : uniformTests d n G)
    (e : Eligible S B d) (hS : G.IsIndepSet (S : Set (Fin n)))
    (hB : G.IsIndepSet (B : Set (Fin n))) {w : ℝ} (hw : 0 ≤ w) (hw' : w ≤ 1.05)
    (D : Test d) :
    BirthInequality G S B d w (fun v => max (raw D (counts G S B v)) 0)
      (raw D (profile G S B d (w/(1+w)))) := by
  let θ := w/(1+w)
  have hd := r.hd
  have hN : 0 < N n d := by unfold N; positivity
  have hθ : 0 ≤ θ := by unfold θ; positivity
  have ht : θ ≤ 21/41 := (div_le_iff₀ (by positivity : 0 < 1+w)).mpr (by linarith)
  have hh := mul_le_mul_of_nonneg_left (h S B e hS hB D θ hθ ht) (div_nonneg hw hN.le)
  refine le_trans (le_of_eq ?_) hh
  dsimp only
  rw [neg_div,sub_eq_add_neg (-(B.card/N n d):ℝ),exp_add,neg_mul,
    neg_pow hd,show w/N n d = w*d/n by unfold N; field_simp]
  unfold eps θ
  field_simp
  <;> ring

end
end Transition.EscapeMarks
#print axioms Transition.EscapeMarks.uniform_whp
#print axioms Transition.EscapeMarks.uniform_inst
