import Transition.SmallActivityBalance
import Transition.SmallActivityGreenCov
namespace Transition.Green
open P8Hardcore Finset Real Local
noncomputable section
open Classical
set_option maxHeartbeats 950000
variable {n : ℕ} (G : Graph n) (u : Fin n → ℝ) (c : Fin n)

def point : State G := ⟨{c}, by simp [SimpleGraph.isIndepSet_iff,Set.pairwise_singleton]⟩

def exceptSite := univ.erase c

def absent := fiberK G (hardCore G u) (exceptSite c) (emptyState G)

def present := fiberK G (hardCore G u) (exceptSite c) (point G c)

def weightOne := ∑ X : State G, if c ∈ X.val then hardCore G u X else 0

def weightZero := ∑ X : State G, if c ∈ X.val then 0 else hardCore G u X

def vacancyAt (X : State G) : ℝ :=
  if ∀ j ∈ X.val, ¬ G.Adj c j then 1 else 0

def inserted (f : State G → ℝ) (X : State G) :=
  if h : Available G X c then f (insertState G X c h) else 0

theorem exists_point (X : State G) :
    X ∈ extFiber G (exceptSite c) (point G c) ↔ c ∈ X.val := by
  simp only [extFiber,mem_filter,mem_univ,true_and]
  constructor
  · intro h
    have hv : c ∈ X.val \ exceptSite c := by rw [h]; simp [point,exceptSite]
    exact (mem_sdiff.mp hv).1
  intro h
  ext i
  by_cases hi : i = c <;> simp [hi,point,exceptSite,h]

theorem empty_absent (X : State G) :
    X ∈ extFiber G (exceptSite c) (emptyState G) ↔ c ∉ X.val := by
  simp only [extFiber,mem_filter,mem_univ,true_and]
  constructor
  · intro h hc
    have hv : c ∈ X.val \ exceptSite c := mem_sdiff.mpr ⟨hc,by simp [exceptSite]⟩
    rw [h] at hv
    simp [emptyState] at hv
  intro h
  ext i
  by_cases hi : i = c <;> simp [hi,emptyState,exceptSite,h]

theorem masses (hu : ∀ i, 0 < u i) :
    0 < weightZero G u c ∧ 0 < weightOne G u c ∧ weightZero G u c + weightOne G u c = 1 := by
  have hm : weightZero G u c + weightOne G u c = 1 := by
    have hs : (∑ X, hardCore G u X) = 1 := by
      let total (I : Fintype (State G)) := ∑ X ∈ @Finset.univ (State G) I, hardCore G u X
      exact (congrArg total (Small.stateFintype_eq G)).trans
        (hardCore_sum G u (fun i => (hu i).le))
    rw [weightZero,weightOne,← sum_add_distrib,← hs]
    exact sum_congr rfl fun X _ => by split <;> simp
  refine ⟨?_,?_,hm⟩
  · unfold weightZero
    refine sum_pos' (fun X _ => by split;exact le_rfl;exact (hardCore_pos G u hu X).le) ?_
    exact ⟨emptyState G,mem_univ _,by simpa [emptyState] using hardCore_pos G u hu (emptyState G)⟩
  unfold weightOne
  refine sum_pos' (fun X _ => by split;exact (hardCore_pos G u hu X).le;exact le_rfl) ?_
  exact ⟨point G c,mem_univ _,by simpa [point] using hardCore_pos G u hu (point G c)⟩

theorem floor {d : ℕ} (hd : DegreeLE G d) (hu : ∀ i, 0 < u i) (hu' : ∀ i, u i ≤ 1.05) :
    u c / 3^(d+1) ≤ weightOne G u c := by
  have h := marginal_floor G u (fun i => (hu i).le) (fun i => by linarith [hu' i]) hd c
  have he : weightOne G u c = mean (hardCore G u) (spin G c) := by simp [weightOne,mean,spin]
  rw [he,Amp.mean_idx]
  exact h

theorem weighted_present (hu : ∀ i, 0 < u i) (f : State G → ℝ) :
    weightOne G u c * mean (present G u c) f = Spread.upper G u c f := by
  have hp := (masses G u c hu).2.1
  have he : (∑ X ∈ extFiber G (exceptSite c) (point G c), hardCore G u X) =
      weightOne G u c := by
    unfold weightOne
    rw [← sum_filter]
    congr 1
    ext X
    rw [exists_point]
    simp
  unfold present Spread.upper mean
  rw [mul_sum]
  refine sum_congr rfl fun X _ => ?_
  rw [fiberK,he]
  dsimp only
  by_cases hx : c ∈ X.val
  · rw [if_pos ((exists_point G c X).mpr hx),if_pos hx,← mul_assoc,mul_div_cancel₀ _ hp.ne']
  simp [exists_point,hx]

theorem weighted_absent (hu : ∀ i, 0 < u i) (f : State G → ℝ) :
    weightZero G u c * mean (absent G u c) f =
      ∑ X : State G, if c ∈ X.val then 0 else hardCore G u X * f X := by
  have hp := (masses G u c hu).1
  have he : (∑ X ∈ extFiber G (exceptSite c) (emptyState G), hardCore G u X) =
      weightZero G u c := by
    rw [show extFiber G (exceptSite c) (emptyState G) = univ.filter (fun X : State G => c ∉ X.val)
      by ext X;rw [empty_absent];simp,sum_filter,weightZero]
    exact sum_congr rfl fun X _ => by by_cases hx : c ∈ X.val <;> simp [hx]
  unfold absent mean
  rw [mul_sum]
  refine sum_congr rfl fun X _ => ?_
  rw [fiberK,he]
  by_cases hx : c ∈ X.val
  · simp [empty_absent,hx]
  rw [if_pos ((empty_absent G c X).mpr hx),if_neg hx,← mul_assoc,mul_div_cancel₀ _ hp.ne']

theorem split_mean (hu : ∀ i, 0 < u i) (f : State G → ℝ) :
    mean (hardCore G u) f = weightZero G u c * mean (absent G u c) f +
      weightOne G u c * mean (present G u c) f := by
  rw [weighted_absent G u c hu,weighted_present G u c hu,Spread.upper]
  unfold mean
  rw [← sum_add_distrib]
  exact sum_congr rfl fun X _ => by by_cases hx : c ∈ X.val <;> simp [hx]

theorem slice_db (hu : ∀ i, 0 < u i) (f : State G → ℝ) :
    weightOne G u c * mean (present G u c) f =
      u c * (weightZero G u c * mean (absent G u c)
        (fun X => vacancyAt G c X * inserted G c f X)) := by
  rw [weighted_absent G u c hu,weighted_present G u c hu,Spread.db G u hu,
    Spread.birth,mean,mul_sum]
  refine sum_congr rfl fun X _ => ?_
  by_cases h : Available G X c
  · have hh := (available_iff_neighbors G X c).mp h
    have hq : vacancyAt G c X = 1 := if_pos hh.2
    simp [h,hh.1,inserted,hq,mul_left_comm]
  simp [h,inserted]
end
end Transition.Green
#print axioms Transition.Green.slice_db