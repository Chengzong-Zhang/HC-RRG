import Transition.RateBranch

namespace Transition.Band
noncomputable section
open Real Finset Classical
variable {d : ℕ} {l : ℝ} {A : Type} [Fintype A]

/-- A finite branch state has an occupancy bit at its root and a nonnegative
unnormalized weight. Zero weight excludes illegal completions. -/
structure Branch (A : Type) [Fintype A] where
  weight : A → ℝ
  occupied : A → Bool
  nonneg : ∀ a, 0 ≤ weight a
  pos : 0 < ∑ a, weight a

def Branch.Z (b : Branch A) := ∑ a, b.weight a
def Branch.vacant (b : Branch A) (a : A) := if b.occupied a then (0:ℝ) else b.weight a
def Branch.occ (b : Branch A) (a : A) := if b.occupied a then b.weight a else 0
def Branch.p (b : Branch A) := (∑ a, b.occ a)/b.Z

theorem Branch.split (b : Branch A) :
    (∑ a, b.occ a) = b.Z*b.p ∧ (∑ a, b.vacant a) = b.Z*(1-b.p) := by
  have hh : (∑ a, b.occ a) = b.Z*b.p := (mul_div_cancel₀ _ b.pos.ne').symm
  refine ⟨hh,?_⟩
  have he : (∑ a, b.vacant a)+(∑ a, b.occ a) = b.Z := by
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro a _
    unfold Branch.vacant Branch.occ
    split <;> simp
  linarith only [he,hh]

theorem Branch.range (b : Branch A) : 0 ≤ b.p ∧ b.p ≤ 1 := by
  have hv : 0 ≤ ∑ a, b.vacant a := sum_nonneg fun a _ => by
    unfold vacant; split; exact le_rfl; exact b.nonneg a
  have ho : 0 ≤ ∑ a, b.occ a := sum_nonneg fun a _ => by
    unfold occ; split; exact b.nonneg a; exact le_rfl
  refine ⟨div_nonneg ho b.pos.le,?_⟩
  have hp : 0 < b.Z := b.pos
  apply le_of_mul_le_mul_left _ hp
  linarith only [b.split.2,hv]

/-- The root factor is λ when occupied and one when vacant. Edges to
occupied children enforce exclusion, independently on each branch. -/
def attach (l : ℝ) (b : Fin d → Branch A) (s : Bool × (Fin d → A)) :=
  if s.1 then l*∏ j, (b j).vacant (s.2 j) else ∏ j, (b j).weight (s.2 j)

def attachZ (l : ℝ) (b : Fin d → Branch A) := ∑ s, attach l b s

theorem attach_zero (b : Fin d → Branch A) :
    (∑ s : Fin d → A, attach l b (false,s)) = ∏ j, (b j).Z := by
  simp only [attach,Bool.false_eq_true,if_false,Branch.Z]
  exact (Fintype.prod_sum (fun j a => (b j).weight a)).symm

theorem attach_one (b : Fin d → Branch A) :
    (∑ s : Fin d → A, attach l b (true,s)) =
      (l*∏ j, (1-(b j).p))*(∏ j, (b j).Z) := by
  simp only [attach,if_true,← mul_sum]
  rw [← Fintype.prod_sum (fun j a => (b j).vacant a)]
  simp_rw [(fun j => (b j).split.2)]
  rw [prod_mul_distrib]
  ring

theorem attach_normalizer (b : Fin d → Branch A) :
    attachZ l b = (1+l*∏ j, (1-(b j).p))*(∏ j, (b j).Z) := by
  unfold attachZ
  rw [Fintype.sum_prod_type,Fintype.sum_bool,attach_one,attach_zero]
  ring

theorem attach_pos (hl : 0 ≤ l) (b : Fin d → Branch A) : 0 < attachZ l b := by
  rw [attach_normalizer]
  have h₁ : 0 ≤ ∏ j, (1-(b j).p) := prod_nonneg (fun j _ => sub_nonneg.mpr (b j).range.2)
  exact mul_pos (by positivity) (prod_pos (fun j _ => (b j).pos))

def joinBranch (l : ℝ) (hl : 0 ≤ l) (b : Fin d → Branch A) : Branch (Bool × (Fin d → A)) where
  weight := attach l b
  occupied := Prod.fst
  nonneg := by
    intro s
    unfold attach
    split
    · refine mul_nonneg hl (prod_nonneg ?_)
      intro j _
      unfold Branch.vacant
      split
      · exact le_rfl
      · exact (b j).nonneg _
    · exact prod_nonneg (fun j _ => (b j).nonneg _)
  pos := attach_pos hl b

theorem attach_root (hl : 0 ≤ l) (b : Fin d → Branch A) :
    (joinBranch l hl b).p = bp l (fun j => (b j).p) := by
  have hz : 0 < ∏ j, (b j).Z := prod_pos (fun j _ => (b j).pos)
  unfold Branch.p
  rw [Fintype.sum_prod_type,Fintype.sum_bool]
  change ((∑ s : Fin d → A, attach l b (true,s))+
    (∑ _s : Fin d → A, (0:ℝ)))/attachZ l b = _
  rw [sum_const_zero,add_zero,attach_one,attach_normalizer,mul_div_mul_right _ _ hz.ne']
  rfl

end
end Transition.Band
#print axioms Transition.Band.attach_root
