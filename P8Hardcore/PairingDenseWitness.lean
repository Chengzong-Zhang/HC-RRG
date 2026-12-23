import P8Hardcore.PairingDefects
import Mathlib.Logic.Equiv.Set

namespace P8Hardcore.Pairing
noncomputable section
open Classical

def transportPairing {A B : Type*} (e : A ≃ B) (p : Pairing A) : Pairing B := by
  refine ⟨e.symm.trans (p.val.trans e), ?_, ?_⟩
  · intro x
    simp only [Equiv.trans_apply, Equiv.symm_apply_apply, p.property.1 _, Equiv.apply_symm_apply]
  · intro x hx
    exact p.property.2 (e.symm x) (e.injective (hx.trans (e.apply_symm_apply x).symm))

theorem transportPairing_apply {A B : Type*} (e : A ≃ B) (p : Pairing A) (x : A) :
    (transportPairing e p).val (e x) = e (p.val x) := by
  change e (p.val (e.symm (e x))) = _
  rw [Equiv.symm_apply_apply]

theorem uniformPairingProb_embedded_pairs {A : Type*} [Fintype A] {m k : ℕ}
    (hA : Fintype.card A = 2 * m) (hk : 2 * k ≤ m)
    (e : Fin (2 * k) ↪ A) (q : Pairing (Fin (2 * k))) :
    uniformPairingProb (fun p => ∀ x, p.val (e x) = e (q.val x)) ≤ (1 / (m : ℝ))^k := by
  let B : A → Prop := fun a => a ∈ Set.range e
  letI : Fintype {x // B x} := Subtype.fintype B
  let t : Fin (2 * k) ≃ {x // B x} := Equiv.ofInjective e e.injective
  let r := transportPairing t q
  have hB : Fintype.card {x // B x} = 2 * k := (Fintype.card_congr t).symm.trans (Fintype.card_fin _)
  have ht (x : Fin (2 * k)) : (t x).val = e x := rfl
  have hr (x : Fin (2 * k)) : (r.val (t x)).val = e (q.val x) := by
    change (t (q.val (t.symm (t x)))).val = _
    rw [Equiv.symm_apply_apply, ht]
  have he : (fun p : Pairing A => ∀ x, p.val (e x) = e (q.val x)) =
      (fun p : Pairing A => ∀ x : {x // B x}, p.val x.val = (r.val x).val) := by
    funext p
    apply propext
    constructor
    · intro h y
      obtain ⟨x, rfl⟩ := t.surjective y
      rw [ht, hr]
      exact h x
    · intro h x
      exact (ht x ▸ (hr x ▸ h (t x)))
  rw [he, uniformPairingProb_eq_card]
  refine uniform_prescribed_probability_le B r hA ?_ hk
  exact (congrArg (fun inst : Fintype {x // B x} => @Fintype.card _ inst)
    (Subsingleton.elim _ (inferInstance : Fintype {x // B x}))).trans hB

private theorem embedding_card_le_functions {A B : Type*} [Fintype A] [Fintype B] :
    Fintype.card (A ↪ B) ≤ (Fintype.card B) ^ Fintype.card A := by
  have h := Fintype.card_le_of_injective
    (fun e : A ↪ B => (e : A → B)) (fun x y hxy => by ext a; exact congrFun hxy a)
  rw [Fintype.card_fun] at h
  exact h

/-- An embedded family of (k) matched pairs supported on (h) vertices.
The local pattern records the distinct labels of its (2k) half-edges. -/
def HasDensePairingWitness {n d : ℕ} (p : Pairing (HalfEdge n d)) (h k : ℕ) : Prop :=
  ∃ (v : Fin h ↪ Fin n) (e : Fin (2 * k) ↪ HalfEdge h d) (q : Pairing (Fin (2 * k))),
    ∀ x, p.val ((v.prodMap (Function.Embedding.refl (Fin d))) (e x)) =
      (v.prodMap (Function.Embedding.refl (Fin d))) (e (q.val x))

theorem densePairingWitness_probability_le {n d h k m : ℕ} (hN : n * d = 2 * m) (hk : 2 * k ≤ m) :
    uniformPairingProb (fun p : Pairing (HalfEdge n d) => HasDensePairingWitness p h k) ≤
      (n : ℝ)^h * ((h : ℝ) * d)^(2 * k) * Fintype.card (Pairing (Fin (2 * k))) *
        (1 / (m : ℝ))^k := by
  let I := (Fin h ↪ Fin n) × ((Fin (2 * k) ↪ HalfEdge h d) × Pairing (Fin (2 * k)))
  let E (i : I) : Fin (2 * k) ↪ HalfEdge n d :=
    i.2.1.trans (i.1.prodMap (Function.Embedding.refl (Fin d)))
  let event (i : I) (p : Pairing (HalfEdge n d)) : Prop :=
    ∀ x, p.val (E i x) = E i (i.2.2.val x)
  have hv : (fun p : Pairing (HalfEdge n d) => HasDensePairingWitness p h k) =
      (fun p => ∃ i ∈ (Finset.univ : Finset I), event i p) := by
    funext p
    exact propext ⟨fun ⟨v, e, q, he⟩ => ⟨⟨v, e, q⟩, Finset.mem_univ _, he⟩,
      fun ⟨i, _, hi⟩ => ⟨i.1, i.2.1, i.2.2, hi⟩⟩
  have hcard : Fintype.card (HalfEdge n d) = 2 * m := by simpa [HalfEdge] using hN
  have hlocal (i : I) := uniformPairingProb_embedded_pairs hcard hk (E i) i.2.2
  have hI : Fintype.card I ≤ n^h * (h * d)^(2 * k) * Fintype.card (Pairing (Fin (2 * k))) := by
    have hV : Fintype.card (Fin h ↪ Fin n) ≤ n^h := by
      simpa only [Fintype.card_fin] using (embedding_card_le_functions (A := Fin h) (B := Fin n))
    have hE : Fintype.card (Fin (2 * k) ↪ HalfEdge h d) ≤ (h * d)^(2 * k) := by
      simpa only [HalfEdge, Fintype.card_prod, Fintype.card_fin] using
        (embedding_card_le_functions (A := Fin (2 * k)) (B := HalfEdge h d))
    dsimp only [I]
    rw [Fintype.card_prod, Fintype.card_prod, ← mul_assoc]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul hV hE)
  rw [hv]
  calc
    _ ≤ ∑ i : I, uniformPairingProb (event i) := uniformPairingProb_union_le Finset.univ _
    _ ≤ ∑ _ : I, (1 / (m : ℝ))^k := Finset.sum_le_sum fun i _ => hlocal i
    _ ≤ _ := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hI) (by positivity)

/-- At fixed (d,h), an excess edge on (h) vertices has a witness of
probability (O_{d,h}(1/n)) in the pairing model. -/
theorem densePairingWitness_excess_probability {n d h : ℕ}
    (hd : 0 < d) (hn : 0 < n) (heven : Even (n * d)) (hlarge : 4 * (h + 1) ≤ n * d) :
    uniformPairingProb (fun p : Pairing (HalfEdge n d) => HasDensePairingWitness p h (h + 1)) ≤
      (((h : ℝ) * d)^(2 * (h + 1)) * Fintype.card (Pairing (Fin (2 * (h + 1)))) *
        (2 / (d : ℝ)) ^ (h + 1)) / n := by
  obtain ⟨m, hm⟩ := heven
  have hN : n * d = 2 * m := by omega
  have hk : 2 * (h + 1) ≤ m := by omega
  refine (densePairingWitness_probability_le hN hk).trans_eq ?_
  have hn₀ : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have hd₀ : (d : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  have hm₀ : (m : ℝ) = (n : ℝ) * d / 2 := by
    have he : (n : ℝ) * d = 2 * (m : ℝ) := by exact_mod_cast hN
    linarith only [he]
  have he : 1 / (m : ℝ) = (1 / (n : ℝ)) * (2 / (d : ℝ)) := by
    rw [hm₀, one_div_div]
    field_simp [hn₀, hd₀]
  have hp : (n : ℝ)^h * (1 / (n : ℝ))^(h + 1) = 1 / (n : ℝ) := by
    rw [pow_succ, ← mul_assoc, div_pow, one_pow, mul_one_div_cancel (pow_ne_zero _ hn₀), one_mul]
  let C := ((h : ℝ) * d)^(2 * (h + 1)) * Fintype.card (Pairing (Fin (2 * (h + 1))))
  rw [he, mul_pow]
  change ((n : ℝ)^h * _) * _ * _ = _
  calc
    _ = ((n : ℝ)^h * (1 / (n : ℝ))^(h + 1)) * (C * (2 / (d : ℝ))^(h + 1)) := by
      dsimp only [C]
      ring
    _ = _ := by rw [hp, one_div, inv_mul_eq_div]; simp only [C, mul_pow]

end
end P8Hardcore.Pairing
