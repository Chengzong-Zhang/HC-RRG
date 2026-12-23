import Transition.EmpiricalCoverBall
import Transition.EmpiricalAddressRandom

namespace Transition.Empirical
open Classical Finset SimpleGraph Part Band P8Hardcore MeasureTheory Address
noncomputable section
set_option maxHeartbeats 1000000

variable {n d q : ℕ} {G : Graph n} {V : Type} {T : SimpleGraph V}
  {N : V → Fin d → V} {π : V → Fin n}

/-- Lifting permits repeated vertices and therefore needs only surjectivity
at each star. The length of the lift is exactly that of the original walk. -/
theorem lift_walk (hN : TreePorts T N) (hc : Covers N G π)
    {i j : Fin n} (p : G.Walk i j) (o : V) (ho : π o = i) :
    ∃ x, π x = j ∧ ∃ v : T.Walk o x, v.length = p.length := by
  induction p generalizing o with
  | nil => exact ⟨o,ho,.nil,rfl⟩
  | @cons i k j h p ih =>
    obtain ⟨a,ha⟩ := hc.onto o k (ho.symm ▸ h)
    obtain ⟨x,hx,v,hv⟩ := ih _ ha
    exact ⟨x,hx,.cons (hN.adj o a) v,by simp [hv]⟩

theorem host_ball_le (hN : TreePorts T N) (hc : Covers N G π)
    (o : V) (r : ℕ) (B : Finset V)
    (hB : ∀ x, (∃ p : T.Walk o x, p.length ≤ r) → x ∈ B) :
    (ball G r (π o)).card ≤ B.card := by
  apply le_trans _ (Finset.card_image_le (s := B) (f := π))
  apply Finset.card_le_card
  intro j hj
  obtain ⟨p,hp⟩ := (Finset.mem_filter.mp hj).2
  obtain ⟨x,hx,v,hv⟩ := lift_walk hN hc p o rfl
  exact mem_image.mpr ⟨x,hB x ⟨v,hv.le.trans hp⟩,hx⟩

variable (hn : 0 < n) (ρ : Fin n → Address q → Fin n)
  (hρ : ∀ j, Covers neighbor G (ρ j)) (ho : ∀ j, ρ j root = j)

/-- A single host spin changes a cylinder frequency by at most the tree
ball size divided by the host order. This includes cyclic host balls. -/
theorem flip_cylinder (i : Fin n) (s t : Fin n → Bool) (hst : ∀ j, j ≠ i → s j = t j)
    (r : ℕ) (B S : Finset (Address q)) (a : ↑S → Bool)
    (hB : ∀ x, (∃ p : (tree q).Walk root x, p.length ≤ r) → x ∈ B)
    (hS : ∀ x ∈ S, ∃ p : (tree q).Walk root x, p.length ≤ r) :
    |(fullyRandomCover hn ρ hρ ho s).freq S a - (fullyRandomCover hn ρ hρ ho t).freq S a| ≤
      B.card / (n:ℝ) := by
  have hN : TreePorts (tree q) (neighbor (q := q)) :=
    ⟨neighbor_adj, neighbor_injective, neighbor_onto⟩
  let c := fullyRandomCover hn ρ hρ ho s
  letI := c.space
  letI := c.prob
  let D (j : Fin n) := {w : c.W | c.proj w root = j}
  let E := ⋃ j ∈ ball G r i, D j
  let A (u : Fin n → Bool) := {w : c.W | readSpin S (u ∘ c.proj w) = a}
  have hE : c.law.real E ≤ B.card / (n:ℝ) := by
    have hc := host_ball_le hN (hρ i) root r B hB
    rw [ho] at hc
    calc
      _ ≤ ∑ j ∈ ball G r i, c.law.real (D j) := measureReal_biUnion_finset_le _ _
      _ = (ball G r i).card / (n:ℝ) := by
        simp only [Measure.real,D,c.uniform,sum_const,nsmul_eq_mul,mul_one_div]
      _ ≤ _ := div_le_div_of_nonneg_right (Nat.cast_le.mpr hc) (Nat.cast_nonneg _)
  have he (w : c.W) (hw : w ∉ E) : w ∈ A s ↔ w ∈ A t := by
    have hc : Covers neighbor G (c.proj w) := shuffled_cover (hρ w.2) w.1
    have heq : readSpin S (s ∘ c.proj w) = readSpin S (t ∘ c.proj w) := by
      funext v
      apply hst
      intro hv
      obtain ⟨p,hp⟩ := hS v v.property
      have hh := (cover_path_close hN hc p hp).symm
      rw [hv] at hh
      exact hw (Set.mem_biUnion (Finset.mem_filter.mpr ⟨mem_univ _,hh⟩) (show w ∈ D _ from rfl))
    exact iff_of_eq (congrArg (· = a) heq)
  have hle (u v : Fin n → Bool) (h : ∀ w, w ∉ E → w ∈ A u → w ∈ A v) :
      c.law.real (A u) ≤ c.law.real (A v) + B.card / (n:ℝ) := by
    refine (measureReal_mono (μ := c.law) (s₁ := A u) (s₂ := A v ∪ E) ?_ (measure_ne_top _ _)).trans
      ((measureReal_union_le _ _).trans (add_le_add_left hE _))
    intro w hw
    by_cases hw' : w ∈ E
    · exact Or.inr hw'
    exact Or.inl (h w hw' hw)
  change |c.law.real (A s) - c.law.real (A t)| ≤ _
  exact abs_sub_le_iff.mpr ⟨by linarith only [hle s t (fun w hw => (he w hw).mp)],
    by linarith only [hle t s (fun w hw => (he w hw).mpr)]⟩

/-- The actual radius-r ball, enumerated without multiplicity. -/
def addressBall {q : ℕ} : ℕ → Address q → Finset (Address q)
  | 0, o => {o}
  | r+1, o => insert o (Finset.univ.biUnion (fun j => addressBall r (neighbor o j)))

theorem mem_addressBall {q : ℕ} (r : ℕ) (o x : Address q) :
    x ∈ addressBall r o ↔ ∃ p : (tree q).Walk o x, p.length ≤ r := by
  induction r generalizing o with
  | zero =>
    simp only [addressBall, Finset.mem_singleton]
    constructor
    · rintro rfl
      exact ⟨.nil,le_rfl⟩
    rintro ⟨p,hp⟩
    cases p with
    | nil => rfl
    | cons _ _ => simp at hp
  | succ r ih =>
    rw [addressBall, Finset.mem_insert, Finset.mem_biUnion]
    constructor
    · rintro (rfl | ⟨j,_,hj⟩)
      · exact ⟨.nil,Nat.zero_le _⟩
      obtain ⟨p,hp⟩ := (ih _).mp hj
      exact ⟨.cons (neighbor_adj o j) p,Nat.succ_le_succ hp⟩
    rintro ⟨p,hp⟩
    cases p with
    | nil => exact Or.inl rfl
    | @cons _ v _ h p =>
      obtain ⟨j,hj⟩ := neighbor_onto _ _ h
      refine Or.inr ⟨j,Finset.mem_univ _,?_⟩
      rw [hj]
      exact (ih _).mpr ⟨p,Nat.le_of_succ_le_succ hp⟩

/-- §19 weighted cylinder distance. The summability condition uses the
actual tree ball, with arbitrary nonnegative weights and no restriction
on host girth. -/
theorem empirical_flip (i : Fin n) (s t : Fin n → Bool) (hst : ∀ j, j ≠ i → s j = t j)
    (r : ℕ → ℕ) (S : ℕ → Finset (Address q)) (a : ∀ k, ↑(S k) → Bool)
    (hS : ∀ k, S k ⊆ addressBall (r k) root)
    (w : ℕ → ℝ) (hw : ∀ k, 0 ≤ w k)
    (hs : Summable (fun k => w k * (addressBall (r k) (root (q := q))).card)) :
    (∑' k, w k * |(fullyRandomCover hn ρ hρ ho s).freq (S k) (a k) -
        (fullyRandomCover hn ρ hρ ho t).freq (S k) (a k)|) ≤
      (∑' k, w k * (addressBall (r k) (root (q := q))).card) / (n:ℝ) := by
  let c (k : ℕ) := w k * (addressBall (r k) (root (q := q))).card
  let d (k : ℕ) := w k * |(fullyRandomCover hn ρ hρ ho s).freq (S k) (a k) -
        (fullyRandomCover hn ρ hρ ho t).freq (S k) (a k)|
  have hd (k : ℕ) : d k ≤ c k / (n:ℝ) := by
    unfold d c
    rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_left
      (flip_cylinder hn ρ hρ ho i s t hst (r k) _ (S k) (a k)
        (fun x => (mem_addressBall _ _ x).mpr)
        (fun x hx => (mem_addressBall _ _ x).mp (hS k hx))) (hw k)
  have hsum : Summable d := Summable.of_nonneg_of_le
    (fun k => mul_nonneg (hw k) (abs_nonneg _)) hd (hs.div_const (n:ℝ))
  exact (hsum.tsum_le_tsum hd (hs.div_const (n:ℝ))).trans_eq (tsum_div_const)

end
end Transition.Empirical

#print axioms Transition.Empirical.flip_cylinder
#print axioms Transition.Empirical.empirical_flip
