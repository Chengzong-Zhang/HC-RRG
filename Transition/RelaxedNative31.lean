import Transition.RelaxedLemma31
import Transition.RelaxedAnchorSwitch
namespace Transition.Relaxed.Native31
open Real Filter Finset
noncomputable section
open Classical
variable {n d m : ℕ} {K C : ℝ}

def independent (p : Pairing n d) (S : Finset (Fin n)) :=
  ∀ i : Fin n, i ∈ S → ∀ j : Fin d, (p.val (i,j)).1 ∉ S

theorem independent_iff (S : Finset (Fin n)) (p : Pairing n d) :
    independent p S ↔ noInternalPairs S p := by
  exact ⟨fun h i hi => h i.1 hi i.2,fun h i hi j => h (i,j) hi⟩

def count (E : Pairing n d → Prop) : ℝ := (univ.filter E).card

def admissible (T : Finset (Fin n) → Pairing n d → Prop) (m : ℕ) (K : ℝ) :=
  ∀ S : Finset (Fin n), S.card = m →
    (n:ℝ)^(-K) ≤ count (fun p => independent p S ∧ T S p) / count (fun p : Pairing n d => independent p S)

def success (T : Finset (Fin n) → Pairing n d → Prop) (m : ℕ) (C : ℝ) (q : Pairing n d) :=
  let r := C * Real.sqrt ((n:ℝ)*Real.log n)
  ∃ p : Pairing n d, (∃ k : ℕ, (k:ℝ) ≤ r ∧ Steps p q k) ∧
    (∃ B : Finset (Fin n), (B.card:ℝ) ≤ 4*r ∧ ∀ i : Stub n d, i.1 ∉ B → q.val i = p.val i) ∧
    ∃ S U : Finset (Fin n), S.card = m ∧ U.card = m ∧ independent p S ∧ independent p U ∧
      T S p ∧ T U p ∧ ((S ∩ U).card:ℝ) ≤ 2*((m:ℝ)/n)^2*n

theorem success_of (T : Finset (Fin n) → Pairing n d → Prop) (q : Pairing n d) (h : twoReach T m K q) :
    success T m (switchRadius d K) q := by
  obtain ⟨k,hk,p,⟨S,U,hs,hu,⟨hi,ht⟩,⟨hj,hv⟩,ho⟩,hr,B,hB,hb⟩ := h
  obtain ⟨l,hl,hs'⟩ := steps_of hr
  refine ⟨p,⟨l,(Nat.cast_le.mpr hl).trans hk,hs'⟩,⟨B,?_,hb⟩,S,U,hs,hu,
    (independent_iff _ _).mpr hi,(independent_iff _ _).mpr hj,ht,hv,ho⟩
  have hB' : (B.card:ℝ) ≤ 4*k := by exact_mod_cast hB
  linarith

theorem cond_count (E F : Pairing n d → Prop) (hp : 0 < uniformFunctionPairingProb n d (simple n d)) :
    uniformFunctionPairingProb n d E / uniformFunctionPairingProb n d F = count E / count F := by
  have h : (Fintype.card (Pairing n d):ℝ) ≠ 0 := by
    intro h
    simp [uniformFunctionPairingProb,h] at hp
  unfold uniformFunctionPairingProb count
  exact div_div_div_cancel_right₀ h _ _

theorem test_of (T : Finset (Fin n) → Pairing n d → Prop)
    (hp : 0 < uniformFunctionPairingProb n d (simple n d))
    (ht : admissible T m K) : tested T m K := by
  intro S hS
  rw [cond_count _ _ hp]
  simpa only [independent_iff] using ht S hS

end
end Transition.Relaxed.Native31
