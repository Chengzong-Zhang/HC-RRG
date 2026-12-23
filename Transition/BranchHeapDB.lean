import Transition.BranchHeapPenalty
namespace Transition.BranchHeap
open Classical MeasureTheory BranchCube BranchFiltration Finset Function Real
open scoped ENNReal
noncomputable section
set_option maxHeartbeats 1000000
set_option linter.unusedSectionVars false

variable {Ω : Type} [m : MeasurableSpace Ω] {b : ℕ} {l q : ℝ}
  {spin : Ω → ℕ → Bool} {T : ℕ → Ω → Ω} {M : Labels Ω} {μ : Measure Ω}
  [IsFiniteMeasure μ] {S : Set Ω} {f : Ω → ℝ}


def occupied (spin : Ω → ℕ → Bool) (v : ℕ) := {x | spin x v = true}

theorem meas_occ (hs : Measurable spin) (v : ℕ) : MeasurableSet (occupied spin v) :=
  ((measurable_pi_apply v).comp hs) (measurableSet_singleton true)

theorem Law.restrict_death (H : Law b l q μ M spin T) (hS : MeasurableSet[M.sets] S) (v : ℕ) :
    ((μ.restrict S).restrict (occupied spin v)).map (T v) =
      ENNReal.ofReal l • (μ.restrict S).restrict (legal b spin v) := by
  have hS' := H.sub S hS
  rw [Measure.restrict_restrict (meas_occ H.read v),Set.inter_comm,
    ← Measure.restrict_restrict hS',Measure.restrict_restrict' hS',Set.inter_comm,
    ← Measure.restrict_restrict hS',← Measure.restrict_smul,← H.death]
  have hinv : S =ᵐ[μ.restrict (occupied spin v)] T v ⁻¹' S :=
    ae_restrict_of_ae (by filter_upwards [H.inv S hS v] with x hx; exact propext hx.symm)
  rw [Measure.restrict_congr_set hinv,Measure.restrict_map (H.toggle v) hS']
  rfl

theorem grad_unchanged {x z : Ω} {k : ℕ} {i : Fin b}
    (hb : 0 < b) (h : ∀ w, w ≠ b*k+i.val → spin z w = spin x w) :
    grad b μ spin f k i z = grad b μ spin f k i x := by
  have hp : past b spin k z = past b spin k x := by
    funext j r
    apply h
    have ht := Nat.mul_le_mul_left b j.isLt
    rw [Nat.mul_succ] at ht
    omega
  have he (c : Bool) : update (packet b spin k z) i c = update (packet b spin k x) i c := by
    funext j
    by_cases hij : j = i
    · subst j; simp
    rw [update_of_ne hij,update_of_ne hij]
    apply h
    exact fun h' => hij (Fin.ext (Nat.add_left_cancel h'))
  simp only [grad,gradAt,hp,slope,he]

theorem parent_vacant {x : Ω} {k : ℕ} {i : Fin b}
    (hb : 0 < b) (h : free (past b spin k x)) :
    ∀ u, ∀ j : Fin b, b*(u+1)+j.val = b*k+i.val → spin x u = false := by
  intro u j he
  have ht := congrArg (· / b) he
  dsimp only at ht
  rw [Nat.add_comm (b*(u+1)),Nat.add_comm (b*k),Nat.add_mul_div_left _ _ hb,
    Nat.add_mul_div_left _ _ hb,Nat.div_eq_of_lt j.isLt,Nat.div_eq_of_lt i.isLt,
    zero_add,zero_add] at ht
  subst k
  exact (free_next hb spin u x).mp h

def childGrad (b : ℕ) (μ : Measure Ω) (spin : Ω → ℕ → Bool) (f : Ω → ℝ) (k : ℕ)
    (i : Fin b) (h : History b (b*k+i.val+1)) : ℝ :=
  if hl : k < b*k+i.val+1 then
    if free h then gradAt b μ spin f k i (fun j => h ⟨j.val, j.isLt.trans hl⟩) (h ⟨k,hl⟩)
    else 0
  else 0

theorem childGrad_eq (hb : 0 < b) (x : Ω) (k : ℕ) (i : Fin b) :
    childGrad b μ spin f k i (past b spin (b*k+i.val+1) x) =
      if spin x (b*k+i.val) then 0 else grad b μ spin f k i x := by
  have hl : k < b*k+i.val+1 := by have := Nat.le_mul_of_pos_left k hb; omega
  rw [childGrad,dif_pos hl,free_next hb,grad]
  cases spin x (b*k+i.val) <;> simp [past]
  rfl

theorem PacketLaw.grad_penalty (H : PacketLaw b q μ spin) (hs : Measurable spin)
    (hf : Integrable f μ) (hb : 128*exp 32 ≤ (b:ℝ)) (hl : 0 ≤ l) (hu : l ≤ 2)
    (hq : 0 < q) (hq' : q < 1) (he : l*(1-q)^(b+1) = q)
    (k : ℕ) (i : Fin b) :
    (∫ x, penalty b l q (childGrad b μ spin f k i (past b spin (b*k+i.val+1) x))
        (packet b spin (b*k+i.val+1) x)*f x ∂μ) ≤
      C b q μ spin f k i/4 + W b q μ spin f (b*k+i.val+1)/4 := by
  have hb' : 0 < b := by exact_mod_cast (lt_of_lt_of_le (by positivity : (0:ℝ) < 128*exp 32) hb)
  have ht := H.penalty_sum hs hf hb hl hu hq hq' he _ (childGrad b μ spin f k i)
    (fun h hh => by simp [childGrad,hh])
  have hsq (x : Ω) : (childGrad b μ spin f k i (past b spin (b*k+i.val+1) x))^2 =
      if spin x (b*k+i.val) then 0 else (grad b μ spin f k i x)^2 := by
    rw [childGrad_eq hb']
    split <;> norm_num
  simp_rw [hsq] at ht
  rw [H.grad_sq0 hs f k i] at ht
  exact ht

end
end Transition.BranchHeap
#print axioms Transition.BranchHeap.PacketLaw.grad_penalty
