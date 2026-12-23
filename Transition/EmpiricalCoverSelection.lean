import Transition.EmpiricalCoverEnergy
import Transition.EmpiricalSelection
import Transition.RateResidualBand
import Transition.TiltResidualLimit

namespace Transition.Empirical
open Classical P8Hardcore Finset Band SimpleGraph Filter Local
open scoped Topology
noncomputable section
attribute [local instance high] Small.stateFintype
set_option maxHeartbeats 4000000

variable {V : Type} [Countable V] {d : ℕ} {T : SimpleGraph V} {N : V → Fin d → V}
variable {o : V}

private abbrev SpinTest (V : Type) := Σ _ : V, Σ S : Finset V, ↑S → Bool

private theorem radius_for_test (hT : T.Connected) (j : SpinTest V) :
    ∃ r, (∃ p : T.Walk o j.1, p.length ≤ r) ∧
      ∀ w ∈ j.2.1, ∃ p : T.Walk o w, p.length ≤ r := by
  let p (v : V) : T.Walk o v := (hT o v).some
  let S := insert j.1 j.2.1
  let r := ∑ w ∈ S, (p w).length
  have h (w : V) (hw : w ∈ S) : ∃ p : T.Walk o w, p.length ≤ r :=
    ⟨p w,single_le_sum (fun x _ => Nat.zero_le (p x).length) hw⟩
  exact ⟨r,h j.1 (mem_insert_self _ _),fun w hw => h w (mem_insert_of_mem hw)⟩

/-- Selection of actual independent sets with vanishing residuals at every
tree site and every finite spin cylinder, inside a prescribed positive-mass event. -/
theorem select_cover_residuals {n : ℕ → ℕ} (hn : ∀ i, 0 < n i)
    (hn' : Tendsto n atTop atTop) (G : ∀ i, Graph (n i))
    (hd : ∀ i, DegreeLE (G i) d) (hT : T.Connected) (hN : TreePorts T N)
    (π : ∀ i, Fin (n i) → V → Fin (n i)) (hπ : ∀ i j, Covers N (G i) (π i j))
    (ho : ∀ i j, π i j o = j)
    (hbad : ∀ r, Tendsto (fun i => badRootFraction (G i) r) atTop (𝓝 0))
    {z : ℕ → ℝ} (hz : ∀ i, 0 < z i) (u : ∀ i, State (G i) → ℝ)
    (hu : ∀ i, normSq (law (G i) (z i)) (u i) = 1)
    {D : ℝ} (hD : 0 ≤ D) (he : ∀ i, birthEnergy (G i) (fun _ => z i) (u i) ≤ D)
    (E : ∀ i, State (G i) → Prop) {η : ℝ} (hη : 0 < η)
    (hE : ∀ᶠ i : ℕ in atTop, η ≤ mean (law (G i) (z i))
      (fun X => if E i X then (u i X)^2 else 0)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ X : ∀ k, State (G (φ k)),
      (∀ k, E (φ k) (X k)) ∧
      ∀ (v : V) (S : Finset V) (x : ↑S → Bool),
        Tendsto (fun k => residualAvg N (z (φ k)) (π (φ k))
          (fun j => decide (j ∈ (X k).val)) v S x) atTop (𝓝 0) := by
  letI : Nonempty V := ⟨o⟩
  letI : Encodable (SpinTest V) := Encodable.ofCountable _
  let decode (k : ℕ) : SpinTest V := (Encodable.decode k).getD ⟨o,∅,fun _ => false⟩
  have hdecode (a : SpinTest V) : decode (Encodable.encode a) = a := by simp [decode]
  let μ (i : ℕ) (X : State (G i)) := law (G i) (z i) X * (u i X)^2
  have hμ (i : ℕ) (X : State (G i)) : 0 ≤ μ i X :=
    mul_nonneg (hardCore_pos _ _ (fun _ => hz i) X).le (sq_nonneg _)
  have hm : ∀ᶠ i : ℕ in atTop, η ≤ mean (μ i) (fun X => if E i X then 1 else 0) := by
    refine hE.mono fun i hi => hi.trans_eq ?_
    unfold mean μ
    exact sum_congr rfl fun X _ => by by_cases h : E i X <;> simp [h]
  let f (i j : ℕ) (X : State (G i)) :=
    let b := decode j
    residualAvg N (z i) (π i) (fun v => decide (v ∈ X.val)) b.1 b.2.1 b.2.2
  have hf (j : ℕ) : Tendsto (fun i => mean (μ i) (fun X => (f i j X)^2)) atTop (𝓝 0) := by
    obtain ⟨r,hr,hs⟩ := radius_for_test (o := o) hT (decode j)
    let M : ℝ := ((d+1)^r:ℕ)
    let R : ℕ := (d+1)^(max (r+r) 1)
    have hupper (i : ℕ) : mean (μ i) (fun X => (f i j X)^2) ≤
        2*(8*M^2*(D+1)/Real.sqrt (n i)+8*M^2*R/(n i:ℝ)) +
          2*(badRootFraction (G i) r)^2 := by
      letI : Nonempty (Fin (n i)) := Fin.pos_iff_nonempty.mp (hn i)
      let b := decode j
      let F (y : ↑b.2.1 → Bool) : ℝ := if y = b.2.2 then 1 else 0
      have hF (y) : 0 ≤ F y ∧ F y ≤ 1 := by unfold F; split <;> norm_num
      have hh := tilted_cover_residual_energy hN (hπ i) (ho i) hr hs (hz i) (hd i)
        F hF hD (u i) (hu i) (he i)
      simpa only [mean,μ,mul_assoc] using hh
    have heta := (((gibbs_residual_error_tendsto M D R).comp hn').const_mul 2).add
      (((hbad r).pow 2).const_mul (2:ℝ))
    simp only [mul_zero,zero_pow (by decide : 2 ≠ 0),add_zero] at heta
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds heta
      (Eventually.of_forall fun i => sum_nonneg fun X _ => mul_nonneg (hμ i X) (sq_nonneg _))
      (Eventually.of_forall hupper)
  obtain ⟨φ,hφ,X,hX,hf'⟩ := diagonal_selection μ hμ E f hη hm hf
  refine ⟨φ,hφ,X,hX,fun v S x => ?_⟩
  let b : SpinTest V := ⟨v,S,x⟩
  have ht := hf' (Encodable.encode b)
  simp only [f] at ht
  rw [hdecode b] at ht
  exact ht

end
end Transition.Empirical

#print axioms Transition.Empirical.select_cover_residuals
