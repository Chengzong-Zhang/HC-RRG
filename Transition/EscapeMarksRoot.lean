import Transition.EscapeUniform

namespace Transition.EscapeMarks
noncomputable section
open Real Finset Classical Filter
variable {n d : ℕ}

def weightedExcess (d : ℕ) (x : ℕ → ℝ) :=
  (∑ i ∈ range (K d), x i/((i:ℝ)+1)) - 3

def BirthConclusion (d n : ℕ) (G : P8Hardcore.Graph n) : Prop :=
  ∀ S B : Finset (Fin n), G.IsIndepSet (S : Set (Fin n)) →
    G.IsIndepSet (B : Set (Fin n)) → Disjoint S B → (B.card:ℝ)/N n d ≤ 0.02*L d →
    ∀ w : ℝ, 0 ≤ w → w ≤ 1.05 →
      BirthInequality G S B d w (fun _ => 1) 1 ∧
      (∀ i < K d, BirthInequality G S B d w (fun v => counts G S B v i)
        (profile G S B d (w/(1+w)) i)) ∧
      BirthInequality G S B d w (fun v => max (weightedExcess d (counts G S B v)) 0)
        (weightedExcess d (profile G S B d (w/(1+w))))

theorem raw_one (x : ℕ → ℝ) : raw (d:=d) none x = 1 := by simp [raw,weight,cut]

theorem raw_single (i : Fin (d+1)) (hi : i.val < K d) (x : ℕ → ℝ) :
    raw (some (some i)) x = x i.val := by
  simp [raw,weight,cut,ite_mul,hi]

theorem raw_plus (x : ℕ → ℝ) : raw (d:=d) (some none) x = weightedExcess d x := by
  unfold raw weightedExcess
  simp only [weight,cut,one_div,div_eq_mul_inv,one_mul]
  apply congrArg (fun y : ℝ => y-3)
  exact sum_congr rfl fun i _ => mul_comm _ _

theorem all_tests (r : BirthDegree d) (hn : 0 < n)
    (G : P8Hardcore.Graph n) (h : uniformTests d n G)
    (ha : ∀ X : P8Hardcore.State G, (X.val.card:ℝ) ≤ 2*L d*N n d) :
    BirthConclusion d n G := by
  intro S B hS hB hSB hsize w hw hw'
  have hd := r.hd
  have hN : 0 < N n d := by unfold N; positivity
  have e : Eligible S B d := ⟨hSB,ha ⟨S,hS⟩,(div_le_iff₀ hN).mp hsize⟩
  have ht := uniform_inst G S B r hn h e hS hB hw hw'
  refine ⟨?_,?_,?_⟩
  · simpa only [raw_one,max_eq_left zero_le_one] using ht none
  · intro i hi
    have hl : 0 ≤ L d := by linarith [r.hL]
    have hi' : i < d+1 := by
      have hk : (K d:ℝ) ≤ 0.001*L d := Nat.floor_le (by positivity)
      have hx : (K d:ℝ) ≤ d := by
        linarith only [hk,(div_le_iff₀ (Nat.cast_pos (α:=ℝ) |>.mpr hd)).mp r.hdL,hl]
      have hkd : K d ≤ d := by exact_mod_cast hx
      omega
    have hh := ht (some (some ⟨i,hi'⟩))
    have he := raw_single (d:=d) ⟨i,hi'⟩ hi
    have hc (v : Fin n) : 0 ≤ counts G S B v i := Nat.cast_nonneg _
    simpa only [he,max_eq_left (hc _)] using hh
  · simpa only [raw_plus] using ht (some none)

theorem birth_conclusion_proved :
    ∀ᶠ d in atTop, P8Hardcore.WithHighProbabilityDegree d (BirthConclusion d) := by
  filter_upwards [birth_degree,Relaxed.independence_upper_proved] with d r h
  obtain ⟨s,hs,_⟩ := scale_exists_bounds r.hd r.hL
  refine whp_pair (uniform_whp r) h (fun n hn G hu ha => all_tests r
    (r.hd.trans hn) G hu (fun X => ?_))
  exact (ha s hs X).trans (mul_le_mul_of_nonneg_right (scale_ceiling r hs)
    (by unfold N; positivity))

/-- Both assertions of the escape-marks lemma hold on one graph event.
The birth estimate permits any independent anchor and every activity in [0,1.05]. -/
def EscapeMarksConclusion : Prop :=
  ∀ᶠ d in atTop, ∀ s, Scale d s → P8Hardcore.WithHighProbabilityDegree d
    (fun n G => BirthConclusion d n G ∧ RestConclusion d s n G)

theorem escape_marks_proved : EscapeMarksConclusion := by
  filter_upwards [birth_conclusion_proved,rest_conclusion_proved] with d hb hr s hs
  exact whp_pair hb (hr s hs) (fun _ _ _ ha hh => ⟨ha,hh⟩)

theorem escape_marks_simultaneous :
    ∀ᶠ d in atTop, P8Hardcore.WithHighProbabilityDegree d
      (fun n G => BirthConclusion d n G ∧
        ∀ s, Scale d s → RestConclusion d s n G ∧
          ∀ X : P8Hardcore.State G, (X.val.card:ℝ) ≤ 2*L d*N n d) := by
  have h : EscapeMarksConclusion := escape_marks_proved
  unfold EscapeMarksConclusion at h
  filter_upwards [birth_degree,h,Relaxed.independence_upper_proved] with d r hm hh
  obtain ⟨s,hs,_⟩ := scale_exists_bounds r.hd r.hL
  apply whp_pair (hm s hs) hh
  intro n _ G hg hi
  refine ⟨hg.1,fun t ht => ?_⟩
  rw [scale_unique r.hd ht hs]
  exact ⟨hg.2,fun X => (hi s hs X).trans (mul_le_mul_of_nonneg_right (scale_ceiling r hs)
    (by unfold N; positivity))⟩

end
end Transition.EscapeMarks
#print axioms Transition.EscapeMarks.escape_marks_simultaneous
#print axioms Transition.EscapeMarks.birth_conclusion_proved
#print axioms Transition.EscapeMarks.escape_marks_proved
