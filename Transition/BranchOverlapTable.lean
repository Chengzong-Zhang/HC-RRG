import Transition.BranchOverlapKL

namespace Transition.Relaxed.Endpoint
noncomputable section
open Finset Real Classical
variable {α β : Type} [Fintype α] [Fintype β]

/-- Pushforward of the genuine finite uniform law. -/
def empirical (u : α → β) (i : β) : ℝ :=
  (∑ a, if u a = i then (1:ℝ) else 0) / Fintype.card α

theorem avg_empirical (u : α → β) (f : β → ℝ) :
    avg (empirical u) f = (∑ a, f (u a)) / Fintype.card α := by
  simp only [avg,empirical,div_mul_eq_mul_div,← sum_div,sum_mul]
  rw [sum_comm]
  simp

def asReal (i : Bool) := if i then (1:ℝ) else 0

theorem two_bits (a b : α → Bool) {p t : ℝ}
    (hn : 0 < (Fintype.card α:ℝ))
    (ha : ∑ i, asReal (a i) = Fintype.card α*p)
    (hb : ∑ i, asReal (b i) = Fintype.card α*p)
    (ht : ∑ i, asReal (a i)*asReal (b i) = Fintype.card α*t)
    (f : Color → ℝ) :
    (∑ i, f (a i,b i)) / Fintype.card α = avg (joint p t) f := by
  have he (x y : Bool) : f (x,y) =
      f (false,false) +
      asReal x * (f (true,false) - f (false,false)) +
      asReal y * (f (false,true) - f (false,false)) +
      asReal x * asReal y * (f (true,true) - f (false,true) - f (true,false) + f (false,false)) := by
    cases x <;> cases y <;> simp [asReal] <;> ring
  rw [div_eq_iff hn.ne']
  simp_rw [fun i => he (a i) (b i)]
  simp only [sum_add_distrib,← sum_mul,ha,hb,ht,sum_const,card_univ,nsmul_eq_mul]
  simp [avg,joint,Fintype.sum_prod_type,Fintype.sum_bool]
  <;> ring

variable {n d : ℕ}
def marked (d : ℕ) (S : Finset (Fin n)) (x : Stub n d) := decide (x.1 ∈ S)
def bits (d : ℕ) (S T : Finset (Fin n)) (x : Stub n d) : Color :=
  (marked d S x,marked d T x)
def table (S T : Finset (Fin n)) (P : Pairing n d) : Pair → ℝ :=
  empirical (fun x => (bits d S T x,bits d S T (P.val x)))

theorem marked_sum (hn : 0 < n) (S : Finset (Fin n)) :
    ∑ x : Stub n d, asReal (marked d S x) =
      Fintype.card (Stub n d)*((S.card:ℝ)/n) := by
  have hn' : 0 < (n:ℝ) := by positivity
  have hsum : ∑ i : Fin n, (if i ∈ S then (1:ℝ) else 0) = S.card := by
    rw [← sum_filter]
    simp
  rw [Fintype.sum_prod_type]
  simp only [asReal,marked,decide_eq_true_eq,sum_const,card_univ,nsmul_eq_mul,
    Fintype.card_prod,Fintype.card_fin,← mul_sum,hsum,Nat.cast_mul]
  field_simp
  <;> ring

theorem perm_sum (P : Pairing n d) (g : Stub n d → ℝ) :
    ∑ x, g (P.val x) = ∑ x, g x := by
  let e : Equiv.Perm (Stub n d) := ⟨P.val,P.val,P.property.1,P.property.1⟩
  exact Equiv.sum_comp e g

theorem table_feasible (hn : 0 < n) (hd : 0 < d) (S T : Finset (Fin n)) (P : Pairing n d)
    (hst : T.card = S.card) (h : jointAnchor S T P) :
    Feasible ((S.card:ℝ)/n) (((S ∩ T).card:ℝ)/n) (table S T P) := by
  have h0 : 0 < (Fintype.card (Stub n d):ℝ) := by
    rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_fin]
    positivity
  have hc (f : Color → ℝ) :
      (∑ x, f (bits d S T x)) / Fintype.card (Stub n d) =
        avg (joint ((S.card:ℝ)/n) (((S ∩ T).card:ℝ)/n)) f := by
    refine two_bits (marked d S) (marked d T) h0 (marked_sum hn S)
      (by rw [marked_sum hn T,hst]) ?_ f
    rw [← marked_sum hn (S ∩ T)]
    apply sum_congr rfl
    intro i _
    by_cases hx : i.1 ∈ S <;> by_cases hy : i.1 ∈ T <;> simp [asReal,marked,hx,hy]
  have he (U : Finset (Fin n)) (hu : noInternalPairs U P) (f : Color → ℝ) :
      (∑ x, f (marked d U x,marked d U (P.val x))) / Fintype.card (Stub n d) =
        avg (joint ((U.card:ℝ)/n) 0) f := by
    refine two_bits (marked d U) (fun x => marked d U (P.val x)) h0
      (marked_sum hn U) ?_ ?_ f
    · exact (perm_sum P (fun x => asReal (marked d U x))).trans (marked_sum hn U)
    rw [mul_zero]
    apply sum_eq_zero
    intro x _
    by_cases hh : x.1 ∈ U
    · simp [marked,asReal,hu x hh]
    simp [marked,asReal,hh]
  constructor
  · intro a
    unfold table empirical
    positivity
  · intro f
    rw [table,avg_empirical]
    exact hc f
  · intro f
    rw [table,avg_empirical]
    exact (congrArg (fun z : ℝ => z / Fintype.card (Stub n d))
      (perm_sum P (fun x => f (bits d S T x)))).trans (hc f)
  · intro f
    rw [table,avg_empirical]
    exact he S h.1 f
  intro f
  rw [table,avg_empirical]
  simpa only [hst] using he T h.2 f

end
end Transition.Relaxed.Endpoint
#print axioms Transition.Relaxed.Endpoint.table_feasible



