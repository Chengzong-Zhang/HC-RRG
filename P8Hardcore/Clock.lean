import P8Hardcore.Model

namespace P8Hardcore
noncomputable section
open Classical

variable {V : Type*} (G : SimpleGraph V)

theorem eraseState_idem (v : V) (X : State G) :
    eraseState G (eraseState G X v) v = eraseState G X v :=
  Subtype.ext Finset.erase_idem

theorem eraseState_of_absent (v : V) (X : State G) (h : v ∉ X.val) :
    eraseState G X v = X :=
  Subtype.ext (Finset.erase_eq_of_not_mem h)

theorem eraseState_insert (v : V) (X : State G) (h : Available G X v) :
    eraseState G (insertState G X v h) v = X :=
  Subtype.ext (Finset.erase_insert h.1)

variable [Fintype V]

theorem hardCore_insert (u : V → ℝ) (X : State G) (v : V) (h : Available G X v) :
    hardCore G u (insertState G X v h) = u v * hardCore G u X := by
  simp [hardCore, weight, insertState, Finset.prod_insert h.1, mul_div_assoc]

theorem siteFiber_erase (v : V) (X : State G) :
    siteFiber G v (eraseState G X v) = siteFiber G v X := by
  simp [siteFiber, eraseState_idem]

theorem siteFiber_shape (v : V) (X : State G) (hX : v ∉ X.val) :
    siteFiber G v X =
      if h : Available G X v then {X, insertState G X v h} else {X} := by
  have member (Y : State G) : Y ∈ siteFiber G v X ↔ eraseState G Y v = X := by
    simp [siteFiber, eraseState_of_absent G v X hX]
  ext Y
  rw [member]
  split_ifs with h
  · simp only [Finset.mem_insert, Finset.mem_singleton]
    constructor
    · intro he
      by_cases hv : v ∈ Y.val
      · right
        apply Subtype.ext
        change Y.val = insert v X.val
        rw [← he]
        exact (Finset.insert_erase hv).symm
      · left
        simpa [eraseState_of_absent G v Y hv] using he
    · rintro (he | he)
      · rw [he, eraseState_of_absent G v X hX]
      · rw [he, eraseState_insert G v X h]
  · simp only [Finset.mem_singleton]
    constructor
    · intro he
      by_cases hv : v ∈ Y.val
      · exfalso
        apply h
        refine ⟨hX, ?_⟩
        rw [← he]
        change G.IsIndepSet (↑(insert v (Y.val.erase v)) : Set V)
        rw [Finset.insert_erase hv]
        exact Y.property
      · simpa [eraseState_of_absent G v Y hv] using he
    · intro he
      rw [he, eraseState_of_absent G v X hX]

theorem siteKernel_nonneg (u : V → ℝ) (hu : ∀ v, 0 < u v) (v : V) (X Y : State G) :
    0 ≤ siteKernel G u v X Y := by
  unfold siteKernel
  split
  · exact div_nonneg (hardCore_pos G u hu Y).le
      (Finset.sum_nonneg fun Z _ => (hardCore_pos G u hu Z).le)
  · rfl

theorem siteKernel_sum (u : V → ℝ) (hu : ∀ v, 0 < u v) (v : V) (X : State G) :
    ∑ Y, siteKernel G u v X Y = 1 := by
  have hmem : X ∈ siteFiber G v X := by simp [siteFiber]
  have hpos : 0 < ∑ Y ∈ siteFiber G v X, hardCore G u Y :=
    (hardCore_pos G u hu X).trans_le <|
      Finset.single_le_sum (fun Y _ => (hardCore_pos G u hu Y).le) hmem
  simp only [siteKernel, ← Finset.sum_filter, Finset.filter_univ_mem, ← Finset.sum_div]
  exact div_self hpos.ne'

theorem siteKernel_balance (u : V → ℝ) (v : V) (X Y : State G) :
    hardCore G u X * siteKernel G u v X Y =
      hardCore G u Y * siteKernel G u v Y X := by
  by_cases h : eraseState G Y v = eraseState G X v
  · have hYX : Y ∈ siteFiber G v X := by simp [siteFiber, h]
    have hXY : X ∈ siteFiber G v Y := by simp [siteFiber, h]
    have hf : siteFiber G v Y = siteFiber G v X := by simp [siteFiber, h]
    rw [siteKernel, if_pos hYX, siteKernel, if_pos hXY, hf]
    rw [← mul_div_assoc, ← mul_div_assoc, mul_comm (hardCore G u X)]
  · simp [siteKernel, siteFiber, h, Ne.symm h]

theorem heatBath_balance (lam : ℝ) (hlam : 0 < lam) (X Y : State G) :
    hardCore G (fun _ => lam) X * heatBath G lam X Y =
      hardCore G (fun _ => lam) Y * heatBath G lam Y X := by
  simp only [heatBath, if_neg hlam.ne', ← mul_div_assoc, Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun v _ => siteKernel_balance G _ v X Y

theorem heatBath_sum [Nonempty V] (lam : ℝ) (hlam : 0 < lam) (X : State G) :
    ∑ Y, heatBath G lam X Y = 1 := by
  simp only [heatBath, if_neg hlam.ne', ← Finset.sum_div]
  rw [Finset.sum_comm]
  simp [siteKernel_sum G _ (fun _ => hlam), Fintype.card_ne_zero]

theorem heatBath_nonneg (lam : ℝ) (hlam : 0 < lam) (X Y : State G) :
    0 ≤ heatBath G lam X Y := by
  simp only [heatBath, if_neg hlam.ne']
  exact div_nonneg (Finset.sum_nonneg fun v _ => siteKernel_nonneg G _ (fun _ => hlam) v X Y)
    (Nat.cast_nonneg _)

theorem site_step_eq (u : V → ℝ) (v : V) (X : State G) (f : State G → ℝ) :
    step (siteKernel G u v) f X =
      (∑ Y ∈ siteFiber G v X, hardCore G u Y * f Y) /
        (∑ Y ∈ siteFiber G v X, hardCore G u Y) := by
  unfold step siteKernel
  simp only [ite_mul, zero_mul, div_mul_eq_mul_div, ← Finset.sum_filter,
    Finset.filter_univ_mem, Finset.sum_div]

private theorem sum_over_erasure (v : V) (F : State G → ℝ) :
    ∑ X, F X =
      ∑ X ∈ Finset.univ.filter (fun X : State G => v ∉ X.val), ∑ Y ∈ siteFiber G v X, F Y := by
  have hm (Y : State G) (_ : Y ∈ Finset.univ) :
      eraseState G Y v ∈ Finset.univ.filter (fun X : State G => v ∉ X.val) := by
    simp [eraseState]
  rw [← Finset.sum_fiberwise_of_maps_to hm F]
  apply Finset.sum_congr rfl
  intro X hX
  simp [siteFiber, eraseState_of_absent G v X (Finset.mem_filter.mp hX).2]

theorem site_birth_bilinear (u : V → ℝ) (hu : ∀ v, 0 < u v) (v : V) (f g : State G → ℝ) :
    mean (hardCore G u) (fun X => f X * (g X - step (siteKernel G u v) g X)) =
      (∑ X, hardCore G u X * if h : Available G X v then
          u v * ((f (insertState G X v h) - f X) * (g (insertState G X v h) - g X))
        else 0) / (1 + u v) := by
  let μ := hardCore G u
  let K := siteKernel G u v
  let B : State G → ℝ := fun X => μ X * if h : Available G X v then
    u v * ((f (insertState G X v h) - f X) * (g (insertState G X v h) - g X)) else 0
  change (∑ X, μ X * (f X * (g X - step K g X))) = (∑ X, B X) / (1 + u v)
  rw [sum_over_erasure G v]
  have hfilter : ∑ X, B X =
      ∑ X ∈ Finset.univ.filter (fun X : State G => v ∉ X.val), B X := by
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro X _
    by_cases hv : v ∉ X.val <;> simp [hv, B, Available]
  rw [hfilter, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro X hX
  have hx := (Finset.mem_filter.mp hX).2
  have pm : 0 < μ X := hardCore_pos G u hu X
  have hp : 0 < u v := hu v
  by_cases ha : Available G X v
  · let Y := insertState G X v ha
    have hne : X ≠ Y := by
      intro he
      have hy : v ∈ Y.val := Finset.mem_insert_self _ _
      rw [← he] at hy
      exact hx hy
    have hy : siteFiber G v Y = siteFiber G v X := by
      simp [siteFiber, eraseState_insert G v X ha, eraseState_of_absent G v X hx, Y]
    have hshape : siteFiber G v X = {X, Y} := by rw [siteFiber_shape G v X hx, dif_pos ha]
    have hweight : μ Y = u v * μ X := hardCore_insert G u X v ha
    have hsingle : X ∉ ({Y} : Finset (State G)) := by simpa using hne
    have hstep : step K g X = (μ X * g X + μ Y * g Y) / (μ X + μ Y) := by
      simp [K, site_step_eq, hshape, Finset.sum_insert hsingle, μ]
    have hstepY : step K g Y = step K g X := by simp [K, site_step_eq, hy]
    simp only [hshape, Finset.sum_insert hsingle, Finset.sum_singleton, hstepY,
      hstep, hweight, B, dif_pos ha]
    change _ = μ X * (u v * ((f Y - f X) * (g Y - g X))) / (1 + u v)
    have hden : μ X + u v * μ X ≠ 0 := by positivity
    have h1 : 1 + u v ≠ 0 := by positivity
    field_simp
    ring
  · have hshape := siteFiber_shape G v X hx
    simp only [dif_neg ha] at hshape
    have hstep : step K g X = g X := by
      change step (siteKernel G u v) g X = g X
      rw [site_step_eq, hshape, Finset.sum_singleton, Finset.sum_singleton]
      change μ X * g X / μ X = g X
      rw [mul_comm, mul_div_cancel_right₀ _ pm.ne']
    simp [hshape, hstep, B, ha]

private theorem site_dirichlet (lam : ℝ) (hl : 0 < lam) (v : V) (f : State G → ℝ) :
    dirichlet (hardCore G fun _ => lam) (siteKernel G (fun _ => lam) v) f =
      (∑ X, hardCore G (fun _ => lam) X * if h : Available G X v then
          lam * (f (insertState G X v h) - f X)^2 else 0) / (1 + lam) := by
  simpa only [dirichlet, pow_two] using site_birth_bilinear G (fun _ => lam) (fun _ => hl) v f f

theorem heatBath_step_eq [Nonempty V] (lam : ℝ) (hl : 0 < lam) (f : State G → ℝ)
    (X : State G) :
    step (heatBath G lam) f X =
      (∑ v, step (siteKernel G (fun _ => lam) v) f X) / (Fintype.card V : ℝ) := by
  unfold step heatBath
  simp only [if_neg hl.ne', div_mul_eq_mul_div, ← Finset.sum_div, Finset.sum_mul]
  rw [Finset.sum_comm]

theorem dirichlet_heatBath [Nonempty V] (lam : ℝ) (hl : 0 < lam) (f : State G → ℝ) :
    dirichlet (hardCore G fun _ => lam) (heatBath G lam) f =
      birthEnergy G (fun _ => lam) f / ((Fintype.card V : ℝ) * (1 + lam)) := by
  let μ := hardCore G (fun _ => lam)
  let N : ℝ := Fintype.card V
  have hN : N ≠ 0 := by
    change (Fintype.card V : ℝ) ≠ 0
    exact_mod_cast (Fintype.card_ne_zero : Fintype.card V ≠ 0)
  have havg : dirichlet μ (heatBath G lam) f =
      (∑ v, dirichlet μ (siteKernel G (fun _ => lam) v) f) / N := by
    unfold dirichlet mean
    rw [Finset.sum_comm]
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro X _
    dsimp only
    rw [heatBath_step_eq G lam hl]
    simp only [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul]
    change μ X * (f X * (f X - _ / N)) = μ X * (f X * (N * f X - _)) / N
    rw [mul_div_assoc, mul_div_assoc, sub_div, mul_comm N, mul_div_cancel_right₀ _ hN]
  rw [havg]
  simp only [μ, site_dirichlet G lam hl, ← Finset.sum_div, div_div, birthEnergy, Finset.mul_sum]
  rw [mul_comm (1 + lam) N, Finset.sum_comm]

end
end P8Hardcore
