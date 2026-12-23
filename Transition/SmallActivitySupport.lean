import Transition.SmallActivityBlock
namespace Transition.Local
open P8Hardcore Finset Real
noncomputable section
open Classical
set_option maxHeartbeats 700000
variable {S : Type} [Fintype S] {μ : S → ℝ} {δ : ℝ}

theorem entropy_sq_support (hp : IsProbability μ) (hδ : 0 < δ)
    (hb : ∀ x, 0 < μ x → δ ≤ μ x) (f : S → ℝ) :
    phiEnt μ (fun x => (f x)^2) ≤ 4 / δ * variance μ f := by
  have hv : 0 ≤ variance μ f := sum_nonneg fun x _ => mul_nonneg (hp.1 x) (sq_nonneg _)
  have hm : 0 ≤ normSq μ f := sum_nonneg fun x _ => mul_nonneg (hp.1 x) (sq_nonneg _)
  rcases hm.eq_or_lt with hm | hm
  · rw [zero_entropy hp (fun x => sq_nonneg (f x)) hm.symm]
    positivity
  let a := mean μ f
  let m := normSq μ f
  have hd : δ ≤ 1 := by
    obtain ⟨x,hx⟩ : ∃ x, 0 < μ x := by
      by_contra! h
      exact (not_lt_of_ge (sum_nonpos (s:=univ) (fun x _ => h x))) (hp.2.symm ▸ zero_lt_one)
    exact (hb x hx).trans ((single_le_sum (f:=μ) (fun y _ => hp.1 y) (mem_univ x)).trans_eq hp.2)
  have hav : δ*a^2 ≤ m := by
    rw [Small.center_norm hp] at hv
    exact (mul_le_of_le_one_left (sq_nonneg _) hd).trans (sub_nonneg.mp hv)
  apply le_of_mul_le_mul_left _ (mul_pos hδ hm)
  rw [mul_assoc δ]
  refine (mul_le_mul_of_nonneg_left
    (entropy_chi hp (f:=fun x => (f x)^2) (fun _ => sq_nonneg _) hm) hδ.le).trans ?_
  refine (mul_le_mul_of_nonneg_left (Small.variance_compare hp _ (a^2)) hδ.le).trans ?_
  rw [show δ * normSq μ f * (4 / δ * variance μ f) =
      4*m * variance μ f by unfold m; field_simp; ring]
  rw [variance,mean,mean,mul_sum,mul_sum]
  refine sum_le_sum fun x _ => ?_
  rcases (hp.1 x).eq_or_lt with hx|hx
  · simp [← hx]
  have hsq : δ * (f x)^2 ≤ m :=
    (mul_le_mul_of_nonneg_right (hb x hx) (sq_nonneg _)).trans
      (single_le_sum (f:=fun y => μ y * (f y)^2)
        (fun y _ => mul_nonneg (hp.1 y) (sq_nonneg _)) (mem_univ x))
  have he : δ * (f x + a)^2 ≤ 4 * m := by
    nlinarith only [hsq,hav,mul_nonneg hδ.le (sq_nonneg (f x - a))]
  calc
    _ = δ * (f x + a)^2 * (μ x * (f x - a)^2) := by ring
    _ ≤ 4*m*(μ x * (f x-a)^2) :=
      mul_le_mul_of_nonneg_right he (mul_nonneg (hp.1 x) (sq_nonneg _))

variable {n : ℕ} (G : Graph n) (B : Finset (Fin n)) (X : State G) (u : Fin n → ℝ)

theorem restricted_partition (hu : ∀ i, 0 < u i) (hu' : ∀ i, u i ≤ 1.05) :
    partition G (restricted G B X u) ≤ (1+1.05)^B.card := by
  let v := restricted G B X u
  let A := univ.filter (fun Y : State G => Y.val ⊆ B)
  have hs : Supported v B := fun k hk => if_neg (fun he => hk (mem_filter.mp he).1)
  have he : partition G v = ∑ Y ∈ A, weight G v Y := by
    rw [← partition_fin]
    exact (sum_subset (subset_univ _) fun Y hY hn =>
      weight_out G v hs Y (fun h => hn (mem_filter.mpr ⟨hY,h⟩))).symm
  let term := fun W : Finset (Fin n) => ∏ _k ∈ W, (1.05:ℝ)
  have hm (Y : State G) : weight G v Y ≤ term Y.val := by
    apply prod_le_prod
    · exact fun k _ => restricted_nonneg G B X u (fun l => (hu l).le) k
    · intro k _
      unfold v restricted
      split
      · exact hu' k
      · norm_num
  rw [he]
  calc
    _ ≤ ∑ Y ∈ A, term Y.val := sum_le_sum fun Y _ => hm Y
    _ = ∑ W ∈ A.image Subtype.val, term W :=
      (sum_image (fun _ _ _ _ e => Subtype.ext e)).symm
    _ ≤ ∑ W ∈ B.powerset, term W := by
      refine sum_le_sum_of_subset_of_nonneg ?_ (fun W _ _ => prod_nonneg fun _ _ => by norm_num)
      intro W hW
      obtain ⟨Y,hY,rfl⟩ := mem_image.mp hW
      exact mem_powerset.mpr (mem_filter.mp hY).2
    _ = _ := by rw [← prod_one_add]; simp

theorem fiber_floor {a q : ℝ} (ha : 0 < a) (ha' : a ≤ 1)
    (hq : 0 < q) (hq' : q ≤ a/(1+1.05)) (hu : ∀ i, a ≤ u i ∧ u i ≤ 1.05)
    (Y) (hY : 0 < fiberK G (hardCore G u) B X Y) :
    q^B.card ≤ fiberK G (hardCore G u) B X Y := by
  have hp (k) := ha.trans_le (hu k).1
  by_cases hy : Y ∈ extFiber G B X
  · let v := restricted G B X u
    have he := sum_restricted G B X u (fun _ => 1)
    simp only [mul_one,partition_fin] at he
    have hw : 0 < weight G u (fixedPart G B X) := prod_pos fun k _ => hp k
    have hZ := partition_pos G u (fun k => (hp k).le)
    rw [fiberK,if_pos hy]
    simp only [hardCore,← sum_div]
    rw [div_div_div_cancel_right₀ hZ.ne',he,weight_restricted G B X u hy,mul_div_mul_left _ _ hw.ne']
    have hsub : (freePart G B Y).val ⊆ B := inter_subset_right
    have hl : a^B.card ≤ weight G v (freePart G B Y) := by
      refine (pow_le_pow_of_le_one ha.le ha' (card_le_card hsub)).trans ?_
      rw [← prod_const]
      refine prod_le_prod (fun _ _ => ha.le) (fun k hk => ?_)
      exact (hu k).1.trans_eq (if_pos (free_subset G B X hy hk)).symm
    refine (pow_le_pow_left₀ hq.le hq' _).trans ?_
    rw [div_pow]
    exact div_le_div₀ ((pow_nonneg ha.le _).trans hl) hl
      (partition_pos G v (restricted_nonneg G B X u (fun k => (hp k).le)))
      (restricted_partition G B X u hp (fun k => (hu k).2))
  · simp [fiberK,hy] at hY

end
end Transition.Local
#print axioms Transition.Local.fiber_floor
