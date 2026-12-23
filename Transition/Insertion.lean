import P8Hardcore.Model
namespace Transition
open P8Hardcore Finset
noncomputable section
open Classical

variable {V : Type} [Fintype V]

/-- Count each extension once for each possible last insertion. -/
theorem last_count (T U : Finset (Finset V)) (i : ℕ)
    (size : ∀ B ∈ U, B.card = i+1)
    (down : ∀ B ∈ U, ∀ v ∈ B, B.erase v ∈ T)
    (f : Finset V → ℝ) :
    ((i:ℝ)+1) * (∑ B ∈ U, f B) =
      ∑ B ∈ T, ∑ v ∈ univ.filter (fun v => v ∉ B ∧ insert v B ∈ U), f (insert v B) := by
  calc
    _ = ∑ B ∈ U, ∑ v ∈ (univ.filter fun v => v ∈ B), f B := by
      rw [mul_sum]
      refine sum_congr rfl fun B hB => ?_
      have hh : (univ.filter fun v => v ∈ B) = B := by ext; simp
      simp [hh, size B hB]
    _ = _ := by
      simp only [sum_filter]
      rw [sum_comm, sum_comm (s:=T)]
      refine sum_congr rfl fun v _ => ?_
      rw [← sum_filter, ← sum_filter]
      refine sum_bij (fun B _ => B.erase v) ?_ ?_ ?_ ?_
      · intro B h
        obtain ⟨a,b⟩ := mem_filter.mp h
        exact mem_filter.mpr ⟨down B a v b, by simp, by rwa [insert_erase b]⟩
      · intro B hB C hC he
        simpa [insert_erase (mem_filter.mp hB).2, insert_erase (mem_filter.mp hC).2]
          using congrArg (insert v) he
      · intro B hB
        obtain ⟨_,hv,hu⟩ := mem_filter.mp hB
        exact ⟨insert v B,mem_filter.mpr ⟨hu,mem_insert_self _ _⟩,erase_insert hv⟩
      · intro B hB
        rw [insert_erase (mem_filter.mp hB).2]

variable (G : SimpleGraph V) (S : Finset V) (σ : Bool)
def layers (i : ℕ) : Finset (Finset V) :=
  univ.filter fun B => B.card = i ∧ Disjoint B S ∧
    (σ = true → G.IsIndepSet (B : Set V))
def freeSites (B : Finset V) : Finset V :=
  S.filter fun u => ∀ v ∈ B, ¬ G.Adj u v
def H (i : ℕ) (w : ℝ) :=
  ∑ B ∈ layers G S σ i, (1+w)^(freeSites G S B).card
def candidates (B : Finset V) : Finset V :=
  univ.filter fun v => v ∉ B ∧ v ∉ S ∧ (σ = true → ∀ u ∈ B, ¬G.Adj u v)
def insertSum (B : Finset V) (w : ℝ) :=
  ∑ v ∈ candidates G S σ B, ((1+w)⁻¹)^((freeSites G S B).filter fun u => G.Adj u v).card

theorem candidates_eq {i : ℕ} {B : Finset V} (hb : B ∈ layers G S σ i) :
    (univ.filter fun v => v ∉ B ∧ insert v B ∈ layers G S σ (i+1)) = candidates G S σ B := by
  obtain ⟨_,hs,hd,hi⟩ := mem_filter.mp hb
  ext v
  simp only [candidates, layers, mem_filter, mem_univ, true_and]
  constructor
  · rintro ⟨hv,_,hdis,hind⟩
    refine ⟨hv,fun h => disjoint_left.mp hdis (mem_insert_self _ _) h,fun h u hu => ?_⟩
    exact (hind h) (mem_insert_of_mem hu) (mem_insert_self _ _) (by rintro rfl; contradiction)
  · rintro ⟨hv,hvs,hne⟩
    refine ⟨hv,by rw [card_insert_of_not_mem hv,hs],?_,?_⟩
    · exact disjoint_left.mpr fun u hu h => (mem_insert.mp hu).elim
        (fun e => hvs (e ▸ h)) (fun a => disjoint_left.mp hd a h)
    · intro h x hx y hy hxy
      rcases mem_insert.mp hx with rfl|hxB
      · rcases mem_insert.mp hy with rfl|hy
        · exact (hxy rfl).elim
        · exact fun a => hne h y hy a.symm
      · rcases mem_insert.mp hy with rfl|hy
        · exact hne h x hxB
        · exact (hi h) hxB hy hxy

theorem last_insertion (i : ℕ) {w : ℝ} (hw : 0 < 1+w) :
    ((i:ℝ)+1) * H G S σ (i+1) w =
      ∑ B ∈ layers G S σ i, (1+w)^(freeSites G S B).card * insertSum G S σ B w := by
  have down : ∀ B ∈ layers G S σ (i+1), ∀ v ∈ B, B.erase v ∈ layers G S σ i := by
    intro B hB v hv
    obtain ⟨_,hc,hd,hi⟩ := mem_filter.mp hB
    exact mem_filter.mpr ⟨mem_univ _,by rw [card_erase_of_mem hv,hc]; simp,
      Disjoint.mono_left (erase_subset _ _) hd,
      fun h => (hi h).mono (fun _ ha => mem_of_mem_erase ha)⟩
  unfold H
  rw [last_count _ _ i (fun _ h => (mem_filter.mp h).2.1) down]
  refine sum_congr rfl fun B hb => ?_
  rw [candidates_eq G S σ hb, insertSum, mul_sum]
  refine sum_congr rfl fun v _ => ?_
  have hfree : freeSites G S (insert v B) =
      (freeSites G S B).filter fun u => ¬ G.Adj u v := by
    ext u
    simp [freeSites, and_assoc, and_comm, and_left_comm]
  rw [hfree, inv_pow, ← div_eq_mul_inv, eq_div_iff (pow_ne_zero _ hw.ne'), ← pow_add]
  rw [add_comm (filter _ _).card, filter_card_add_filter_neg_card_eq_card]
end
end Transition
