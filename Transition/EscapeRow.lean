import Transition.EscapeDeathPlus
import Transition.EscapeFlow
import Transition.EscapeEnergy
import Transition.EscapeNear

namespace Transition.EscapeMarks
noncomputable section
open Classical Finset Real Filter P8Hardcore
variable {d n : ℕ}

abbrev Probe (d : ℕ) := Option (Option (Fin (K d)))
abbrev Row (d : ℕ) := ℝ × ℝ × ℝ × ℝ × (Fin (K d+1) → ℝ)

def idx (d i : ℕ) : Fin (K d+1) := ⟨min i (K d),Nat.lt_succ_of_le (min_le_right _ _)⟩
def column (x : Row d) (i : ℕ) := x.2.2.2.2 (idx d i)
def covered (x : Row d) := x.2.2.1-column x 0
def tiltedColumn (x : Row d) (i : ℕ) := (if i=0 then 1-x.2.1 else 1)*column x i
def activity (x : Row d) := (d:ℝ)*x.1*exp (-x.2.2.2.1-x.2.1*column x 0)

def payoff (j : Probe d) (x : ℕ → ℝ) :=
  match j with
  | none => 1
  | some none => weightedExcess d x
  | some (some i) => x i.val

def limitScore (d : ℕ) := 1+(K d:ℝ)*d
def penalty (d : ℕ) := 1000*(d:ℝ)*(limitScore d+3)

def outflow (j : Probe d) (x : Row d) :=
  match j with
  | none => x.2.2.2.1
  | some none => covered x-3*x.2.2.2.1+3*eps d +
      penalty d * max (covered x-0.05*L d) 0
  | some (some i) => ((i.val:ℝ)+1)*column x (i.val+1)

def gapTest (j : Probe d) (x : Row d) :=
  activity x * (payoff j (tiltedColumn x)-eps d) - outflow j x

def multiplier (x : Row d) (j : Probe d) := min (eps d) (max (gapTest j x) 0)

theorem mult_bounds (x : Row d) (j : Probe d) :
    0 ≤ multiplier x j ∧ multiplier x j ≤ eps d :=
  ⟨le_min (exp_nonneg _) (le_max_right _ _),min_le_left _ _⟩

theorem mult_gain (x : Row d) (j : Probe d) : 0 ≤ multiplier x j * gapTest j x := by
  rcases le_total 0 (gapTest j x) with h|h
  · exact mul_nonneg (mult_bounds x j).1 h
  · simp [multiplier,max_eq_right h,min_eq_right (show 0 ≤ eps d from exp_nonneg _)]

theorem multiplier_cont (d : ℕ) : Continuous (multiplier (d:=d)) := by
  apply continuous_pi
  intro j
  have he (x : Row d) (i : ℕ) :
      (if i=0 then 1-x.2.1 else 1) = 1-(if i=0 then 1 else 0)*x.2.1 := by
    split <;> ring
  rcases j with _ | (_ | i) <;>
    simp only [multiplier,gapTest,activity,column,covered,payoff,tiltedColumn,outflow,
      weightedExcess,he] <;> fun_prop

def rows (d : ℕ) : Set (Row d) :=
  Set.Icc 0 (2,1,(d:ℝ),(d:ℝ),fun _ => (d:ℝ))

theorem mult_uniform (d : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, ∀ x ∈ rows d, ∀ y ∈ rows d, dist x y ≤ d/N n d →
      ∀ j, |multiplier x j-multiplier y j| ≤ δ := by
  have hc : IsCompact (rows d) := isCompact_Icc
  have hu := hc.uniformContinuousOn_of_continuous (multiplier_cont d).continuousOn
  obtain ⟨η,hη,hh⟩ := Metric.uniformContinuousOn_iff.mp hu δ hδ
  filter_upwards [eventually_gt_atTop (0:ℕ),tendsto_natCast_atTop_atTop.eventually
    (eventually_gt_atTop ((d:ℝ)^2/η))] with n hn hn' x hx y hy hxy j
  have hl : (d:ℝ)/N n d < η := by
    rw [N,div_div_eq_mul_div,← sq,div_lt_iff₀ (by positivity)]
    exact ((div_lt_iff₀ hη).mp hn').trans_eq (mul_comm _ _)
  have hd := hh x hx y hy (hxy.trans_lt hl)
  simpa only [Real.dist_eq] using (dist_pi_le_iff hδ.le).mp hd.le j

def data (G : Graph n) (S B : Finset (Fin n)) (w : ℝ) (d : ℕ) : Row d :=
  (w,w/(1+w),S.card/N n d,B.card/N n d,
    fun i => ((classSet G S B i.val).card:ℝ)/N n d)

theorem data_col (G : Graph n) (S B : Finset (Fin n)) (w : ℝ) {i : ℕ} (hi : i ≤ K d) :
    column (data G S B w d) i = ((classSet G S B i).card:ℝ)/N n d := by
  simp [column,data,idx,min_eq_left hi]

theorem data_covered (G : Graph n) (S B : Finset (Fin n)) (w : ℝ) :
    covered (data G S B w d) = deficit G S B d := by
  rw [covered,data_col G S B w (Nat.zero_le _)]
  rfl

theorem data_mem (G : Graph n) (S B : Finset (Fin n)) {w : ℝ} (hw : 0 ≤ w)
    (hu : w ≤ 1.05) (hn : 0 < n) (hd : 0 < d) : data G S B w d ∈ rows d := by
  have hN : 0 < N n d := by unfold N; positivity
  have h (A : Finset (Fin n)) : (A.card:ℝ)/N n d ≤ d := by
    rw [div_le_iff₀ hN,N,mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hd.ne')]
    exact Nat.cast_le.mpr (by simpa using card_le_univ A)
  have ha (A : Finset (Fin n)) : 0 ≤ (A.card:ℝ)/N n d := by positivity
  have hb : 0 ≤ w/(1+w) := by positivity
  have hc : w/(1+w) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
  exact ⟨⟨hw,hb,ha S,ha B,fun i => ha (classSet G S B i.val)⟩,
    show w ≤ 2 by linarith,hc,h S,h B,fun i => h (classSet G S B i.val)⟩

end
end Transition.EscapeMarks
#print axioms Transition.EscapeMarks.mult_uniform
