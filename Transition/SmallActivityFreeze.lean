import Transition.SmallActivitySemantic101
import Transition.SmallActivitySelected
namespace Transition.Part
open P8Hardcore Finset
noncomputable section
open Classical
set_option maxHeartbeats 800000
variable {n : ℕ}
variable (G : Graph n) (W : Finset (Fin n))

open Local
def ball (r : ℕ) (i : Fin n) := univ.filter (Close G r i)

def selected (L : Fin n → Fin n) (B : Finset (Fin n)) :=
  ∃ i ∈ W, block W L i = B

theorem selected_iff (L : Fin n → Fin n) {B : Finset (Fin n)} {i : Fin n} (hi : i ∈ B) :
    selected W L B ↔ i ∈ W ∧ block W L i = B := by
  refine ⟨?_,fun h => ⟨i,h⟩⟩
  rintro ⟨j,hj,rfl⟩
  obtain ⟨_,hi,h⟩ := (block_mem _ _ _ _).mp hi
  exact ⟨hi,(block_same W L hi hj).mpr h⟩

def flag (L : Fin n → Fin n) (B : Finset (Fin n)) : ℝ :=
  if selected W L B then 1 else 0

theorem sum_flag (L : Fin n → Fin n) (i : Fin n) :
    (∑ B : Finset (Fin n), if i ∈ B then flag W L B else 0) =
      if i ∈ W then 1 else 0 := by
  rw [sum_eq_single (block W L i)]
  · by_cases hi : i ∈ W
    · rw [if_pos hi,if_pos (block_self W L hi),flag,if_pos]
      exact ⟨i,hi,rfl⟩
    simp [block,hi]
  · intro B _ hne
    by_cases hi : i ∈ B
    · simp [flag,hi,selected_iff W L hi,Ne.symm hne]
    simp [hi]
  simp

variable {k r R : ℕ} {ζ η : ℝ} {L : Oracle k n} (s : Seed k n)
    (u : Fin n → ℝ) (g : Field G) (c : ℝ)
def marked (R : ℕ) (X : State G) :=
  univ.filter fun i => c ≤ labelMean G u g (ball G R) i X

theorem block_close (hv : Valid G L r η ζ) {B : Finset (Fin n)} {i j : Fin n}
    (hi : i ∈ W) (hb : block W (L s W) i = B)
    (hj : j ∈ B) : Close G r i j := by
  rw [← hb] at hj
  obtain ⟨_,hj,he⟩ := (block_mem _ _ _ _).mp hj
  exact hv.1 s W i j hi hj he.symm

theorem label_frozen (R : ℕ) (j : Fin n) {B : Finset (Fin n)} (hb : B ⊆ ball G R j)
    {X Y : State G} (h : Y.val \ B = X.val \ B) :
    labelMean G u g (ball G R) j Y = labelMean G u g (ball G R) j X := by
  have he : Y.val \ ball G R j = X.val \ ball G R j := by
    ext x
    by_cases hx : x ∈ ball G R j
    · simp [hx]
    have hn : x ∉ B := fun h => hx (hb h)
    have hm : x ∈ Y.val \ B ↔ x ∈ X.val \ B := by rw [h]
    simpa [hx,hn] using hm
  simp only [labelMean,condSq,extFiber,he]

theorem selected_off (hv : Valid G L r η ζ) (hR : 2*r ≤ R)
    {B : Finset (Fin n)} {X Y : State G} (h : Y.val \ B = X.val \ B)
    (hx : selected (marked G u g c R X) (L s (marked G u g c R X)) B) :
    selected (marked G u g c R Y) (L s (marked G u g c R Y)) B := by
  obtain ⟨i,hi,hb⟩ := hx
  have hag : Agree G (marked G u g c R Y) (marked G u g c R X) r i := by
    intro j hj
    have hsub : B ⊆ ball G R j := by
      intro v hv'
      exact mem_filter.mpr ⟨mem_univ _,
        (hj.symm.trans (block_close G _ s hv hi hb hv')).mono (by omega)⟩
    simp only [marked,mem_filter,label_frozen G u g R j hsub h]
  obtain ⟨hi',he⟩ := hv.2.1 s _ _ _ hag
  exact ⟨i,hi'.mpr hi,he.trans hb⟩

def marking (L : Oracle k n) (R : ℕ) (B : Finset (Fin n)) (X : State G) :=
  flag (marked G u g c R X) (L s (marked G u g c R X)) B

theorem marking_frozen (hv : Valid G L r η ζ) (hR : 2*r ≤ R) (B : Finset (Fin n)) :
    Frozen G B (marking G s u g c L R B) := by
  intro X Y h
  unfold marking flag
  exact if_congr ⟨selected_off G s u g c hv hR h.symm,selected_off G s u g c hv hR h⟩ rfl rfl

theorem marking_cycle (hv : Valid G L r η ζ) (hR : 2*r ≤ R)
    (hball : ∀ i, SingleCycle (G.comap (fun j : ↥(ball G R i) => j.val)))
    (B : Finset (Fin n)) (X : State G) (hp : 0 < marking G s u g c L R B X) :
    SingleCycle (G.comap (fun i : ↥B => i.val)) := by
  unfold marking flag at hp
  split at hp
  next ht =>
    obtain ⟨i,hi,hb⟩ := ht
    have hsub : B ⊆ ball G R i := by
      intro j hj
      exact mem_filter.mpr ⟨mem_univ _,(block_close G _ s hv hi hb hj).mono (by omega)⟩
    let e : ↥B → ↥(ball G R i) := fun j => ⟨j.val,hsub j.property⟩
    exact cycle_comap _ e (fun x y h => Subtype.ext (congrArg (fun j : ↥(ball G R i) => j.val) h)) (hball i)
  exact False.elim (lt_irrefl _ hp)

theorem df_inside {d : ℕ} (hd : 3 ≤ d) {a : ℝ} (ha : 0 < a) (ha' : a ≤ 1) :
    ∃ γ : ℝ, 0 < γ ∧ ∀ m : ℕ, ∀ J : Graph m, DegreeLE J d →
      ∀ v : Fin m → ℝ, (∀ i, a ≤ v i ∧ v i ≤ 1.05) →
      ∀ f h : Field J, Legal J h → ∀ b : ℝ,
      ∀ (q t T : ℕ), 2*t ≤ T → ∀ ϵ z : ℝ, ∀ A : Oracle q m, Valid J A t ϵ z →
      (∀ i, SingleCycle (J.comap (fun j : ↥(ball J T i) => j.val))) →
      ∀ σ : Seed q m,
      γ * mean (hardCore J v) (fun X => ∑ i ∈ marked J v f b T X, v i * (h i X)^2) ≤
      mean (hardCore J v) (fun X => ∑ B, marking J σ v f b A T B X * kInside J B v h X) := by
  obtain ⟨γ,hγ,h⟩ := inside_bound hd ha ha'
  refine ⟨γ,hγ,?_⟩
  intro m J hJ v hv f w hw b q t T hT ϵ z A hA hb σ
  apply h m J hJ v hv w hw _ _ (marking_frozen J σ v f b hA hT) _
    (marking_cycle J σ v f b hA hT hb)
  · exact fun X i => sum_flag _ _ i
  intro B X
  unfold marking flag
  split <;> norm_num
end
end Transition.Part
#print axioms Transition.Part.marking_frozen
#print axioms Transition.Part.marking_cycle
#print axioms Transition.Part.df_inside
