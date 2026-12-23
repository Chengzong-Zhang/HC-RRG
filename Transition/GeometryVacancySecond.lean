import Transition.GeometryVacancyComparison

namespace Transition.Vacancy
noncomputable section
open P8Hardcore Real Finset Classical Filter
variable {n d : ℕ} {G : Graph n} {H Y : Finset (Fin n)} {w : Fin n → ℝ} {β : ℝ}

theorem second_hits (r : Ready d β) (h : Admissible d β G H w)
    (hu : mass d w ≤ (1+β/4)*L d)
    (hs : y d β ≤ 0.01) (hn : 1 ≤ y d β^2*N n d)
    (hY : Y.card = ⌊y d β*N n d⌋₊) (hy : Y ⊆ H)
    (hout : ∀ i ∈ Y, (1-y d β)*d ≤ (d:ℝ)-degreeInto G H i) :
    y d β*(1-wMean Y w-23*y d β)*total G H w (trunc d β) ≤
      tested G H Y w (trunc d β) := by
  obtain ⟨he0,he1,he2⟩ := medium_total r h hu
  obtain ⟨hx,_,_,_⟩ := large_bounds r h
  obtain ⟨hn₀,hG,he,hcut,hH₀,hw,hsw,hB⟩ := h
  have hcap : (H.card:ℝ) ≤ cap d 0*n := by rwa [r.cap_normal]
  obtain ⟨hH,hH'⟩ := size_small r le_rfl r.pos.le hn₀ hcap
  obtain ⟨h₀,h₁,h₂⟩ := slot_ranges r.hd hG hH hH' Y hw
  have hl : mass d w ≤ 1.1*L d := hu.trans
    (mul_le_mul_of_nonneg_right (by linarith [r.small]) (by linarith [r.hL]))
  have hq := (slot_close r le_rfl r.pos.le hn₀ hcap hw hsw hl h₀).2.1
  have hg := hit_large r hs hn hH hY hy hw hout h₁ (by linarith) (sub_le_self _ h₀) h₂
  have hy' : 0 < y d β := rpow_pos_of_pos r.hp _
  have hw' := wmean_range Y hw
  let g := y d β*(1-wMean Y w-3*y d β)
  have hg₀ : 0 ≤ g := mul_nonneg hy'.le (by linarith [hw'.1])
  have hg₁ : g ≤ 1 := (mul_le_of_le_one_right hy'.le (by linarith [hw'.2])).trans
    (by linarith)
  have hh := (abs_le.mp ((high_tested r.hd r.hL r.small he hcap hw hsw hx hy).trans
    (medium_error r hu H))).1
  have hk : g*expected G d H w - 2*tiny d β*(n*exp (-mass d w)) ≤
      tested G H Y (rounded d ∘ w) (trunc d β) := by
    unfold expected g
    linarith only [hh,mul_le_mul_of_nonneg_left hg (Nat.cast_nonneg (α:=ℝ) (n-H.card))]
  have ha := sums_transfer r hG hw (by unfold trunc power; positivity : 0 ≤ trunc d β) H Y
  refine le_trans ?_ (test_arithmetic (by positivity) r.ht.le r.negligible hg₀ hg₁
    he1 he2 he0 hk ha.2.2.1 ha.2.2.2.2)
  apply mul_le_mul_of_nonneg_right _ ha.2.2.2.1
  unfold g
  linarith only [tiny_y r]

theorem second_total (r : Ready d β) (h : Admissible d β G H w)
    (hu : mass d w ≤ (1+β/4)*L d) :
    let z := (d:ℝ)/n*total G H w (trunc d β)
    |z/(d*exp (-mass d w))-1| ≤ 7*power d (-β/3) ∧
    0 < total G H w (trunc d β) ∧
    (graphExcess G H w (trunc d β):ℝ) ≤ L d^2*N n d := by
  intro z
  obtain ⟨_,h₁,h₂⟩ := medium_total r h hu
  have hn : 0 < (n:ℝ) := Nat.cast_pos.mpr h.1
  have hd := r.hp
  have hh : tiny d β ≤ power d (-β/3) :=
    rpow_le_rpow_of_exponent_le r.one (by linarith [r.pos])
  have he : z/(d*exp (-mass d w)) = total G H w (trunc d β)/(n*exp (-mass d w)) := by
    unfold z
    field_simp
    ring
  rw [he]
  refine ⟨?_,(mul_pos (by linarith [r.negligible] : 0 < 1-7*tiny d β) (by positivity)).trans_le h₁,
    (large_bounds r h).2.2.1⟩
  have hp := (le_div_iff₀ (by positivity : 0 < (n:ℝ)*exp (-mass d w))).mpr h₁
  have hq := (div_le_iff₀ (by positivity : 0 < (n:ℝ)*exp (-mass d w))).mpr h₂
  exact abs_le.mpr ⟨by linarith only [hp,hh],by linarith only [hq,hh,r.ht]⟩
end
end Transition.Vacancy
#print axioms Transition.Vacancy.second_total
#print axioms Transition.Vacancy.second_hits

