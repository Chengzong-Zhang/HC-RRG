import Transition.SmallActivityClose
namespace Transition.Part
open P8Hardcore Finset
noncomputable section
open Classical
set_option maxHeartbeats 800000
variable {n : ℕ}
variable (G : Graph n) (W : Finset (Fin n))

variable (k : ℕ) (π : Rank n)

theorem label_close (t : ℕ) (i : Fin n) :
    Close G (k+t) i (labels G k π t W i) := by
  induction t generalizing W i with
  | zero =>
    rw [labels,base]
    exact hop_close (first_min π i ⟨i,self_hop _ _ _⟩).1
  | succ t ih =>
    rw [labels]
    split
    · exact (ih _ _).mono (by omega)
    split
    next hn =>
      have ha := close_adj (show G.Adj i hn.choose from (mem_filter.mp hn.choose_spec).2)
      split
      · exact (ha.trans (ih _ _)).mono (by omega)
      rcases min_choice i hn.choose with e | e
      · rw [e]; exact close_refl
      rw [e]; exact ha.mono (by omega)
    exact close_refl

theorem label_eq {Z : Finset (Fin n)} {i : Fin n} (t : ℕ)
    (h : Agree G W Z (k+2*t+1) i) : labels G k π t W i = labels G k π t Z i := by
  induction t generalizing W Z i with
  | zero =>
    rw [labels,labels,base,base,(h.mono (show k+1 ≤ _ by omega)).hop_eq]
  | succ t ih =>
    have hm := (h.mono (show 1 ≤ _ by omega)).peel_mem
    rw [labels,labels]
    by_cases hp : i ∈ peel G W
    · rw [if_pos hp,if_pos (hm.mp hp)]
      exact ih _ (h.mono (show k+2*t+1+1 ≤ _ by omega)).peeled
    rw [if_neg hp,if_neg (mt hm.mpr hp)]
    have he := (h.mono (show 1 ≤ _ by omega)).N_eq
    rw [← he]
    by_cases hn : (N G W i).Nonempty
    · rw [dif_pos hn,dif_pos hn]
      have ha := close_adj (show G.Adj i hn.choose from (mem_filter.mp hn.choose_spec).2)
      have hj := h.shift ha (show 1+(k+2*t+1+1) ≤ _ by omega)
      simp only [(hj.mono (show 1 ≤ _ by omega)).peel_mem,ih _ hj.peeled]
    rw [dif_neg hn,dif_neg hn]

def block (L : Fin n → Fin n) (i : Fin n) :=
  if i ∈ W then W.filter (fun j => L j = L i) else ∅

theorem block_mem (L : Fin n → Fin n) (i j : Fin n) :
    j ∈ block W L i ↔ i ∈ W ∧ j ∈ W ∧ L j = L i := by
  by_cases hi : i ∈ W <;> simp [block,hi]

theorem label_radius (t : ℕ) {i j : Fin n}
    (h : labels G k π t W i = labels G k π t W j) :
    Close G (k+t+(k+t)) i j := by
  have hi := label_close G W k π t i
  rw [h] at hi
  exact hi.trans (label_close G W k π t j).symm

theorem block_eq {Z : Finset (Fin n)} {i : Fin n} {t : ℕ} (ht : t < k)
    (h : Agree G W Z (8*k+2) i) :
    block W (labels G k π t W) i = block Z (labels G k π t Z) i := by
  ext j
  rw [block_mem,block_mem]
  by_cases hc : Close G (k+t+(k+t)) i j
  · rw [h i close_refl,h j (hc.mono (by omega)),
      label_eq G W k π t (h.mono (by omega)),label_eq G W k π t (h.shift hc (by omega))]
  have hne (A) : labels G k π t A j ≠ labels G k π t A i :=
    fun e => hc (label_radius G A k π t e.symm)
  simp [hne]
end
end Transition.Part
#print axioms Transition.Part.block_eq
