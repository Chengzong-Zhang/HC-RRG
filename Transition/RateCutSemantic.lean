import Transition.RateThin
import Transition.RateCut

namespace Transition
open Real Filter Finset P8Hardcore
noncomputable section
open Classical
variable {n d : ℕ}

theorem rate_cut_thin_whp :
    ∀ᶠ d in atTop, WithHighProbabilityDegree d
      (fun n G => RateCut d n G ∧ RateThin d n G) := by
  filter_upwards [rate_cut_whp,rate_thin_whp] with d hc ht
  exact whp_pair hc ht (fun _ _ _ h k => ⟨h,k⟩)

theorem rate_ordered (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) :
    cutCount G S S =
      2*(((S ×ˢ S).filter (fun ij => ij.1 < ij.2 ∧ G.Adj ij.1 ij.2)).card:ℝ) := by
  let f := fun i j => if i < j ∧ G.Adj i j then (1:ℝ) else 0
  have he (i j : Fin n) : adjacencyEntry G i j = f i j+f j i := by
    unfold adjacencyEntry f
    rcases lt_trichotomy i j with h|h|h
    · simp [h,not_lt.mpr h.le]
    · subst j
      simp
    · simp [h,not_lt.mpr h.le,show G.Adj j i ↔ G.Adj i j from ⟨fun h => h.symm,fun h => h.symm⟩]
  rw [← sum_boole,sum_product,cutCount]
  simp only [he,sum_add_distrib]
  rw [sum_comm (f:=fun i j => f j i),two_mul]

/-- Vertex averages, neighbor sums and one edge per increasing pair. -/
def RateCutThinSemantic (d n : ℕ) (G : SimpleGraph (Fin n)) :=
  let avg := fun x : Fin n → ℝ => (∑ i, x i)/n
  let t := 1/(Real.log d)^4
  (∀ a : ℝ, 0 ≤ a → ∀ x y : Fin n → ℝ,
    (∀ i, 0 ≤ x i ∧ x i ≤ a) → (∀ i, 0 ≤ y i ∧ y i ≤ a) →
    |avg (fun i => x i*(∑ j ∈ univ.filter (G.Adj i), y j))-d*avg x*avg y| ≤
      t*d*avg x*avg y+1000*(Real.log d/t)*a*(avg x+avg y)) ∧
  (∀ S : Finset (Fin n),
    let u := (S.card:ℝ)/((n:ℝ)/d)
    let v := (((S ×ˢ S).filter (fun ij => ij.1 < ij.2 ∧ G.Adj ij.1 ij.2)).card:ℝ)/((n:ℝ)/d)
    u ≤ 8*Real.log d →
    u ≤ 2*Real.log d+8*Real.log (Real.log d)*(1+v)/Real.log d)

theorem rate_cut_thin_semantic (G : SimpleGraph (Fin n)) (hc : RateCut d n G)
    (ht : RateThin d n G) : RateCutThinSemantic d n G := by
  constructor
  · intro a ha x y hx hy
    have h := hc a ha x y hx hy
    simpa only [rateAvg,rateAdj,L,adjacencyEntry,ite_mul,one_mul,zero_mul,← sum_filter] using h
  · intro S u v hu
    have h := ht S hu
    rw [rate_ordered,mul_div_mul_left _ _ (by norm_num : (2:ℝ) ≠ 0)] at h
    exact h

theorem rate_cut_thin_semantic_proved :
    ∃ D : ℕ, ∀ d ≥ D, ∀ ε : ℝ, 0 < ε → ∃ n₀ : ℕ, ∀ n ≥ n₀, Even (n*d) → d < n →
    let Ω := {G : SimpleGraph (Fin n) // ∀ v, (G.neighborSet v).ncard = d}
    0 < Fintype.card Ω ∧
    1-ε ≤ ((univ.filter (fun G : Ω => RateCutThinSemantic d n G.val)).card:ℝ)/Fintype.card Ω := by
  apply eventually_atTop.mp
  filter_upwards [rate_cut_thin_whp] with d h ε hε
  have hh : WithHighProbabilityDegree d (RateCutThinSemantic d) :=
    whp_pair h h (fun _ _ G hk _ => rate_cut_thin_semantic G hk.1 hk.2)
  obtain ⟨n₀,h₀⟩ := hh (min ε (1/2)) (by positivity)
  refine ⟨n₀,fun n hn he hd' => ?_⟩
  have hp := h₀ n hn he hd'
  unfold uniformProb at hp
  constructor
  · change 0 < Fintype.card (RegularGraph d n)
    by_contra! hz
    rw [Nat.eq_zero_of_le_zero hz,Nat.cast_zero,div_zero] at hp
    linarith [min_le_right ε (1/2)]
  · exact (sub_le_sub_left (min_le_left ε (1/2)) 1).trans hp

end
end Transition
#print axioms Transition.rate_cut_thin_whp
#print axioms Transition.rate_ordered
#print axioms Transition.rate_cut_thin_semantic_proved
