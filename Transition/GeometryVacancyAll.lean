import Transition.GeometryVacancyRates
import Transition.GeometryVacancyGrid

namespace Transition.Vacancy
noncomputable section
open P8Hardcore Real Finset Classical Filter
variable {n d : ℕ} {β : ℝ}

def relativeEvent (d : ℕ) (β : ℝ) (Y : Palette d → Prop) (n : ℕ) (G : Graph n) :=
  gridControl (cap d β) none
    (fun H f => relativeControl d H f none (paintWeight d) Y (power d (-0.988))) G

def trimmedEvent (d : ℕ) (β : ℝ) (Y : Palette d → Prop) (n : ℕ) (G : Graph n) :=
  gridControl (cap d 0) none (fun H f =>
    productControl d H f none (paintWeight d) Y (trunc d β) (error d β) (power d (-1.45))) G

def exceptionalEvent (d : ℕ) (β : ℝ) (n : ℕ) (G : Graph n) :=
  gridControl (cap d 0) none (fun H f =>
    countControl d H f none (paintWeight d) (trunc d β) (power d (-1.4)) (L d^2/d*n)) G

def allEvents (d : ℕ) (β : ℝ) (n : ℕ) (G : Graph n) :=
  (relativeEvent d β (fun _ => True) n G ∧ relativeEvent d β (paintHit d) n G) ∧
  (trimmedEvent d β (fun _ => True) n G ∧ trimmedEvent d β (paintHit d) n G) ∧
  exceptionalEvent d β n G

theorem joint_event {A B : (n : ℕ) → Graph n → Prop} (ha : WithHighProbabilityDegree d A)
    (hb : WithHighProbabilityDegree d B) :
    WithHighProbabilityDegree d (fun n G => A n G ∧ B n G) :=
  whp_pair ha hb (fun _ _ _ a b => ⟨a,b⟩)

theorem all_events_whp (hβ : 0 < β) (hu : β ≤ 0.001) :
    ∀ᶠ d : ℕ in atTop, WithHighProbabilityDegree d (allEvents d β) := by
  filter_upwards [large_degree,eventually_ge_atTop 2,slack hβ] with d hd hd' hs
  have hp : 0 < (d:ℝ) := Nat.cast_pos.mpr hd.1
  have hL : 0 < L d := by linarith [hd.2]
  obtain ⟨h₀,h₁,h₂⟩ := cap_rates hd' hd.2 hβ hu hs hβ.le le_rfl
  obtain ⟨h₃,h₄,h₅⟩ := cap_rates hd' hd.2 hβ hu hs le_rfl hβ.le
  have first (Y : Palette d → Prop) : WithHighProbabilityDegree d (relativeEvent d β Y) := by
    apply relative_whp hd' h₀ h₁ Y (by unfold power; positivity)
    have hh : power d (-1+β+β) ≤ power d (-0.988) :=
      rpow_le_rpow_of_exponent_le (by exact_mod_cast hd.1 : (1:ℝ) ≤ d) (by linarith)
    have hh' : 0 < power d (-0.988) := by unfold power; positivity
    linarith only [hh,h₂,hh']
  have second (Y : Palette d → Prop) : WithHighProbabilityDegree d (trimmedEvent d β Y) := by
    apply product_whp hd' h₃ h₄ Y (by unfold trunc power; positivity)
      (by unfold power; positivity) (by unfold error power; positivity)
    rw [add_zero] at h₅
    exact h₅.trans_le (product_rate hd' hu)
  have third : WithHighProbabilityDegree d (exceptionalEvent d β) := by
    exact count_whp hd' h₃ h₄ (by unfold trunc power; positivity)
      (by positivity : 0 ≤ 0.2*L d) (by unfold power; positivity) (exceptional_rate hd' hd.2)
  exact joint_event (joint_event (first _) (first _))
    (joint_event (joint_event (second _) (second _)) third)
end
end Transition.Vacancy
#print axioms Transition.Vacancy.all_events_whp
