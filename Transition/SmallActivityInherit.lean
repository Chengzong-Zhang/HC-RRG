import Transition.SmallActivityCross
namespace Transition.Amp
open P8Hardcore Finset Real
noncomputable section
open Classical
set_option maxHeartbeats 800000
open Local
variable {n : ℕ} (G : Graph n) (u : Fin n → ℝ) (g : Field G) (W : ℝ)

open Part SimpleGraph
def Balls (R : ℕ) := ∀ i, SingleCycle (G.comap (fun j : ↥(ball G R i) => j.val))

variable {m : ℕ} (f : Fin m → Fin n)
theorem balls_inherit (hf : Function.Injective f) {R : ℕ} (h : Balls G R) :
    Balls (G.comap f) R := by
  intro i
  let φ : G.comap f →g G := ⟨f,fun {_ _} he => he⟩
  have hm (j) (hj : j ∈ ball (G.comap f) R i) : f j ∈ ball G R (f i) := by
    obtain ⟨p,hp⟩ := (mem_filter.mp hj).2
    exact mem_filter.mpr ⟨mem_univ _,p.map φ,by rw [Walk.length_map]; exact hp⟩
  let e : ↥(ball (G.comap f) R i) → ↥(ball G R (f i)) := fun j => ⟨f j,hm _ j.property⟩
  have he : Function.Injective e := fun _ _ hxy => Subtype.ext (hf
    (congrArg (fun z : ↥(ball G R (f i)) => z.val) hxy))
  exact cycle_comap _ e he (h (f i))

theorem deg_inherit (hf : Function.Injective f) (A : Finset (Fin m)) (i : Fin m) :
    deg (G.comap f) A i = deg G (A.image f) (f i) := by
  have hh : (Part.N (G.comap f) A i).image f = Part.N G (A.image f) (f i) := by
    ext j
    simp only [Part.N,mem_image,mem_filter]
    constructor
    · rintro ⟨x,⟨hx,ha⟩,rfl⟩
      exact ⟨⟨x,hx,rfl⟩,ha⟩
    rintro ⟨⟨x,hx,rfl⟩,ha⟩
    exact ⟨x,⟨hx,ha⟩,rfl⟩
  rw [deg,deg,← hh,card_image_of_injective _ hf]

theorem sparse_inherit (hf : Function.Injective f) {η size : ℝ} (h : SparseTo G η size) :
    SparseTo (G.comap f) η size := by
  intro A ha
  have ht := h (A.image f) (by rw [card_image_of_injective _ hf]; exact ha)
  rw [card_image_of_injective _ hf,totalDeg,sum_image hf.injOn] at ht
  simpa only [totalDeg,deg_inherit G f hf] using ht
end
end Transition.Amp
#print axioms Transition.Amp.balls_inherit
#print axioms Transition.Amp.sparse_inherit
