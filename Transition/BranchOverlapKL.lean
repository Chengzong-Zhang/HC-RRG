import Transition.RelaxedAnchorEntropy

/-! §3. The four projection laws of a feasible endpoint table determine
the exact difference of the two relative entropies. All support facts
are consequences of nonnegative weights and the projection laws. -/
namespace Transition.Relaxed.Endpoint
noncomputable section
open Real Finset Classical
variable {α β : Type} [Fintype α] [Fintype β]

def avg (μ f : α → ℝ) := ∑ x, μ x * f x
def kl (μ ν : α → ℝ) := avg μ (fun x => Real.log (μ x / ν x))
def Projects (μ : α → ℝ) (ν : β → ℝ) (u : α → β) :=
  ∀ f : β → ℝ, avg μ (fun x => f (u x)) = avg ν f

theorem projected_pos {μ : α → ℝ} {ν : β → ℝ} {u : α → β} {x : α}
    (hμ : ∀ a, 0 ≤ μ a) (hu : Projects μ ν u) (hx : 0 < μ x) :
    0 < ν (u x) := by
  let f : β → ℝ := fun b => if b = u x then 1 else 0
  have h : 0 < avg μ (fun a => f (u a)) := by
    refine sum_pos' (fun a _ => mul_nonneg (hμ a) ?_) ⟨x,mem_univ _,?_⟩
    · dsimp only [f]; split <;> norm_num
    · simpa [f] using hx
  rw [hu f] at h
  simpa [avg,f] using h

theorem kl_projection {μ : α → ℝ} {ν : β → ℝ} {u v : α → β}
    (hμ : ∀ a, 0 ≤ μ a) (hu : Projects μ ν u) (hv : Projects μ ν v) :
    kl μ (fun a => ν (u a)*ν (v a)) =
    avg μ (fun a => Real.log (μ a)) - 2 * avg ν (fun b => Real.log (ν b)) := by
  have hh : kl μ (fun a => ν (u a)*ν (v a)) =
      avg μ (fun a => Real.log (μ a)) -
      avg μ (fun a => Real.log (ν (u a))) - avg μ (fun a => Real.log (ν (v a))) := by
    unfold kl avg
    rw [← sum_sub_distrib,← sum_sub_distrib]
    apply sum_congr rfl
    intro a _
    rcases (hμ a).eq_or_lt with ha|ha
    · simp [← ha]
    have h := projected_pos hμ hu ha
    have h' := projected_pos hμ hv ha
    dsimp only
    rw [Real.log_div ha.ne' (mul_pos h h').ne',Real.log_mul h.ne' h'.ne']
    ring
  rw [hh,hu (fun b => Real.log (ν b)),hv (fun b => Real.log (ν b))]
  ring

theorem kl_transform {μ ν : α → ℝ} {w : α → ℝ} {Z : ℝ}
    (hμ : ∀ a, 0 ≤ μ a) (h1 : ∑ a, μ a = 1)
    (hν : ∀ a, 0 ≤ ν a) (hw : ∀ a, 0 ≤ w a)
    (hp : ∀ a, 0 < μ a → 0 < ν a ∧ 0 < w a)
    (hZ : ∑ a, ν a*w a = Z) (hz : 0 < Z) :
    avg μ (fun a => Real.log (w a)) - Real.log Z ≤ kl μ ν := by
  have h (a : α) :
      μ a * Real.log (w a) - μ a * Real.log Z - μ a * Real.log (μ a / ν a) ≤
      ν a * w a / Z - μ a := by
    rcases (hμ a).eq_or_lt with ha|ha
    · simpa [← ha] using div_nonneg (mul_nonneg (hν a) (hw a)) hz.le
    obtain ⟨hv,hf⟩ := hp a ha
    have hq := mul_le_mul_of_nonneg_left
      (Real.log_le_sub_one_of_pos (div_pos (div_pos (mul_pos hv hf) hz) ha)) ha.le
    rw [Real.log_div (by positivity) ha.ne',Real.log_div (mul_pos hv hf).ne' hz.ne',
      Real.log_mul hv.ne' hf.ne',mul_sub (μ a) (_ / μ a),mul_div_cancel₀ _ ha.ne'] at hq
    rw [Real.log_div ha.ne' hv.ne']
    linarith only [hq]
  have hs := sum_le_sum (s:=univ) (fun a _ => h a)
  simp only [sum_sub_distrib,← sum_div,← sum_mul,h1,hZ,div_self hz.ne',one_mul,sub_self] at hs
  exact sub_nonpos.mp hs

abbrev Color := Bool × Bool
abbrev Pair := Color × Color

def bit (p : ℝ) (i : Bool) := if i then p else 1-p

def joint (p t : ℝ) (i : Color) :=
  if i.1 then (if i.2 then t else p-t) else (if i.2 then p-t else 1-2*p+t)

def product (μ : Bool → ℝ) (i : Color) := μ i.1 * μ i.2

def edge₁ (x : Pair) : Color := (x.1.1,x.2.1)
def edge₂ (x : Pair) : Color := (x.1.2,x.2.2)
def base (p : ℝ) (x : Pair) := joint p 0 (edge₁ x) * joint p 0 (edge₂ x)

structure Feasible (p t : ℝ) (R : Pair → ℝ) : Prop where
  nonneg : ∀ a, 0 ≤ R a
  row : Projects R (joint p t) Prod.fst
  col : Projects R (joint p t) Prod.snd
  first : Projects R (joint p 0) edge₁
  second : Projects R (joint p 0) edge₂

variable {p t : ℝ} {R : Pair → ℝ}

theorem joint_projections (p t : ℝ) :
    Projects (joint p t) (bit p) Prod.fst ∧ Projects (joint p t) (bit p) Prod.snd := by
  constructor <;> intro f <;>
    simp [avg,Fintype.sum_prod_type,Fintype.sum_bool,joint,bit] <;> ring

theorem joint_nonneg (_hp : 0 < p) (hu : p < 1/2) (ht : 0 ≤ t) (ht' : t ≤ p)
    (c : Color) : 0 ≤ joint p t c := by
  unfold joint
  split_ifs <;> linarith

theorem kl_identity (hp : 0 < p) (hu : p < 1/2) (ht : 0 ≤ t) (ht' : t ≤ p)
    (hR : Feasible p t R) :
    kl R (fun x => joint p t x.1 * joint p t x.2) =
      2*kl (joint p 0) (product (bit p)) + kl R (base p) -
        2*kl (joint p t) (product (bit p)) := by
  obtain ⟨h₁,h₂⟩ := joint_projections p 0
  obtain ⟨h₃,h₄⟩ := joint_projections p t
  unfold base product
  rw [kl_projection hR.nonneg hR.row hR.col,kl_projection hR.nonneg hR.first hR.second,
    kl_projection (joint_nonneg hp hu le_rfl hp.le) h₁ h₂,
    kl_projection (joint_nonneg hp hu ht ht') h₃ h₄]
  ring

end
end Transition.Relaxed.Endpoint
#print axioms Transition.Relaxed.Endpoint.kl_identity
#print axioms Transition.Relaxed.Endpoint.kl_transform

