import Transition.GeometryVacancyFieldSuperLocal
import Transition.GeometryVacancyFieldPenaltyBound
namespace Transition.Field
noncomputable section
open Real P8Hardcore Finset Classical Filter Vacancy
variable {C l β : ℝ} {n d : ℕ} {G : Graph n} {H : Finset (Fin n)} {p : Fin n → ℝ}

namespace Supersolution
variable {t : ℝ}
variable {S : Finset (Fin n)} {a : ℝ}
theorem low_sum (r : Ready d β) (e : Supersolution G l p)
    (ha : ∀ i ∉ H, p i ≤ power d (-β)) :
    let w := high (· ∈ H) p
    (∑ i, low (· ∈ H) p i) ≤ 1.05*total G H w (trunc d β) +
      power d (-β)*graphExcess G H w (trunc d β) := by
  intro w
  have hd : 0 < power d (-β) := rpow_pos_of_pos r.hp _
  have hm : 0 ≤ trunc d β := rpow_nonneg (Nat.cast_nonneg _) _
  have hw := high_range (· ∈ H) e.range
  rw [← raw_trimmed G H w hm,← raw_excess G H w hm,← sum_boole,mul_sum,mul_sum,← sum_add_distrib]
  refine sum_le_sum (fun i _ => ?_)
  have hr : 0 ≤ raw G H w i := by
    unfold raw
    split
    · exact prod_nonneg (fun j _ => sub_nonneg.mpr ((hw j).2.trans (by norm_num)))
    · exact le_rfl
  split_ifs with h
  · rw [mul_one]
    exact ((low_range e.range (A:=(· ∈ H)) ha hd.le i).2).trans
      (le_add_of_nonneg_left (mul_nonneg (by norm_num) (le_min hr hm)))
  · rw [min_eq_left (not_lt.mp h),mul_zero,add_zero]
    exact (e.low_bound r ha i).trans (mul_le_mul_of_nonneg_right e.bounded hr)

theorem low_mass (r : Ready d β) (e : Supersolution G l p) (hn : 0 < n)
    (ha : ∀ i ∉ H, p i ≤ power d (-β)) (hc : Claim d β n G)
    (hh : (H.card:ℝ) ≤ 10*N n d*L d) (hb : (1+β/5)*L d ≤ B d H p) :
    0 ≤ M d H p ∧ M d H p ≤ 2.1*power d (-β/6)+power d (-β)*L d^2 := by
  have hw := high_range (· ∈ H) e.range
  have h₁ := (hc H _ hw (fun i hi => if_neg hi)).2.2 hh
    ((mul_le_mul_of_nonneg_right (show 1+β/6 ≤ 1+β/5 by linarith [r.pos])
      (by linarith [r.hL])).trans hb)
  have hd := r.hp
  have hp : 0 < (n:ℝ) := by positivity
  have hD : 0 < power d (-β) := rpow_pos_of_pos r.hp _
  unfold M Vacancy.mass
  refine ⟨mul_nonneg (by positivity) (sum_nonneg (fun i _ =>
    (low_range e.range (A:=(· ∈ H)) ha hD.le i).1)),?_⟩
  refine (mul_le_mul_of_nonneg_left (low_sum r e ha) (by positivity : 0 ≤ (d:ℝ)/n)).trans ?_
  have he : (d:ℝ)/n*(power d (-β)*(L d^2*N n d)) = power d (-β)*L d^2 := by
    unfold N
    field_simp
    ring
  have h₂ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h₁.2 hD.le)
    (by positivity : 0 ≤ (d:ℝ)/n)
  rw [he] at h₂
  linarith only [h₁.1,h₂]

def LargeProfile (C : ℝ) (d n : ℕ) (G : Graph n) :=
  let β := jointSmall C/10000
  ∀ s : ℝ, Scale d s → ∀ l : ℝ, ∀ p : Fin n → ℝ, Supersolution G l p →
  ∀ H : Finset (Fin n),
  (∀ i ∈ H, power d (-β)/2 ≤ p i) →
  (∀ i ∉ H, p i ≤ power d (-β)) →
  let b := log l
  (0.985*L d ≤ B d H p →
    (H.card:ℝ) ≤ 10*N n d*L d ∧ 0.48 ≤ h b ∧
    B d H p ≤ h b*s+power d (-jointKappa C/3)) ∧
  ((1+β/5)*L d ≤ B d H p →
    ∃ x ∈ Set.Ioc (0:ℝ) 0.15, -0.1 ≤ b-x ∧
      slope d s x b ≤ power d (-2*(jointKappa C/10)) ∧
      |Vacancy.mass d p-(L d+b-log x)| ≤ power d (-2*(jointKappa C/10)))

/-- Only the large-B branch of cr:profile. The field satisfies exact local
branch equations here. No assertion about exactness for finite-graph marginals
is required or made. -/
theorem large_profile_whp (hC : 1000 ≤ C) :
    ∀ᶠ d : ℕ in atTop, WithHighProbabilityDegree d (LargeProfile C d) := by
  let β := jointSmall C/10000
  have hC' : 1 ≤ C := by linarith
  obtain ⟨hβ,hβ',hk,hk'⟩ := exponents hC'
  filter_upwards [joint_graph_profile hC,lemma64_proved C hC',ready_eventually hβ hβ',
    exterior_slack hk hk'] with d hj hv r hsl
  refine whp_pair hj hv ?_
  intro n hdn G h₁ h₂
  unfold LargeProfile
  dsimp only
  intro s hs l p e H hin hout
  have hl : exp (log l) ≤ 1.05 := by rw [exp_log e.activity]; exact e.bounded
  have hn := r.hd.trans hdn
  let S := H.filter (fun i => jointSmall C < p i)
  let T := H \ S
  have hS : S ⊆ H := filter_subset _ _
  have hST : Disjoint S T := disjoint_left.mpr (fun _ h₁ h₂ => (mem_sdiff.mp h₂).2 h₁)
  have hU : S ∪ T = H := union_sdiff_of_subset hS
  have hs₀ (i : Fin n) (hi : i ∈ S) : jointSmall C ≤ h (log l-z l (p i)) := by
    rw [e.logistic]
    exact (mem_filter.mp hi).2.le
  have ht₀ (i : Fin n) (hi : i ∈ T) :
      power d (-β)/2 ≤ h (log l-z l (p i)) ∧ h (log l-z l (p i)) ≤ 2*jointSmall C := by
    rw [e.logistic]
    obtain ⟨hh,hnot⟩ := mem_sdiff.mp hi
    have hu : p i ≤ jointSmall C := le_of_not_gt (fun ht => hnot (mem_filter.mpr ⟨hh,ht⟩))
    exact ⟨hin i hh,by linarith [(e.sites i).1]⟩
  have hfield := (h₁ s (log l) hs hl S T hST (fun i => z l (p i)) hs₀ ht₀ e.joint_test).2
  simp only [e.logistic,high_mass S T hST hU] at hfield
  have hN : 0 < N n d := div_pos (Nat.cast_pos.mpr hn) r.hp
  have hstep (hb : 0.985*L d ≤ B d H p) : (H.card:ℝ) ≤ 10*N n d*L d ∧
      0.48 ≤ h (log l) ∧ B d H p ≤ h (log l)*s+power d (-jointKappa C/3) := by
    obtain ⟨_,ha,hb',hc⟩ := hfield hb
    rw [← add_div,← Nat.cast_add,← card_union_of_disjoint hST,hU,div_lt_iff₀ hN] at hb'
    exact ⟨by linarith only [hb'],ha,hc⟩
  refine ⟨hstep,?_⟩
  intro hb
  have hh := hstep ((mul_le_mul_of_nonneg_right
    (by linarith : 0.985 ≤ 1+jointSmall C/10000/5) (by linarith [r.hL])).trans hb)
  obtain ⟨hm,hm'⟩ := low_mass r e hn hout h₂ hh.1 hb
  rw [mass_split d H p]
  exact large_exterior r hs hsl.1 hsl.2.1 hsl.2.2 hl hh.2.1 hb hh.2.2 hm hm'

theorem weighted_branch (e : Supersolution G l p) (i : Fin n) (hs : S ⊆ H)
    (hp : ∀ j ∈ S, a ≤ p j) :
    row G (low (· ∈ H) p) i/(1-p i) + a*(∑ j ∈ S, adjacencyEntry G i j) ≤ z l (p i) := by
  refine le_trans ?_ (e.dominates i)
  have h₀ : ∑ j ∈ S, adjacencyEntry G i j =
      ∑ j ∈ neighbors G i, if j ∈ S then (1:ℝ) else 0 := by
    simp only [neighbors,adjacencyEntry,← sum_filter,filter_filter]
    congr 1
    ext j
    simp [and_comm]
  rw [h₀,mul_sum,row,sum_div,← sum_add_distrib]
  refine sum_le_sum fun j hj => ?_
  have hq := e.edges i j (mem_filter.mp hj).2
  by_cases h : j ∈ H
  · simp only [low,if_pos h,zero_div,zero_add]
    refine le_trans ?_ (phi_lower (e.sites i).1.le (e.sites j).1.le hq)
    split
    next h => simpa using hp j h
    next => simpa using (e.sites j).1.le
  · have hnot : j ∉ S := fun hj => h (hs hj)
    simp only [low,if_neg h,if_neg hnot,mul_zero,add_zero,phi]
    have hh : 0 < 1-p i := by linarith [(e.range i).2]
    have hv : 0 < 1-p j/(1-p i) := sub_pos.mpr ((div_lt_one hh).mpr (by linarith))
    linarith only [log_le_sub_one_of_pos hv]

theorem shifted (e : Supersolution G l p) (i : Fin n) (hs : S ⊆ H)
    (hp : ∀ j ∈ S, a ≤ p j) {u : ℝ} (hu : (1-p i)*u ≤ row G (low (· ∈ H) p) i) :
    a*(∑ j ∈ S, adjacencyEntry G i j) ≤ z l (p i)-max 0 u := by
  have h₀ : 0 < 1-p i := by linarith [(e.range i).2]
  have h₁ : 0 ≤ row G (low (· ∈ H) p) i := by
    refine sum_nonneg fun j _ => ?_
    unfold low
    split
    · exact le_rfl
    · exact (e.sites j).1.le
  have h₂ : max 0 u ≤ row G (low (· ∈ H) p) i/(1-p i) :=
    max_le (div_nonneg h₁ h₀.le) ((le_div_iff₀ h₀).mpr (by rwa [mul_comm]))
  linarith only [h₂,weighted_branch e i hs hp]

theorem trim_mass (e : Supersolution G l p) (hN : 1 ≤ N n d)
    {V : Finset (Fin n)} (hv : V ⊆ H) (hh : (V.card:ℝ) ≤ 2*(y d β*N n d)) :
    B d H p ≤ B d (H \ V) p+2*y d β := by
  have hN' : 0 < N n d := by linarith
  have hs := high_mass (p:=p) (d:=d) (H \ V) V sdiff_disjoint (sdiff_union_of_subset hv)
  have ht := high_mass (p:=p) (d:=d) (H \ V) ∅ (by simp) (by simp : (H \ V) ∪ ∅ = H \ V)
  have h₀ : (∑ i ∈ V, p i) ≤ V.card := by
    refine (sum_le_sum (s:=V) (g:=fun _ => (1:ℝ)) (fun i _ => ?_)).trans_eq (by simp)
    exact (e.range i).2.trans (by norm_num)
  rw [← hs,← ht,sum_empty,add_zero,add_div]
  exact add_le_add le_rfl ((div_le_iff₀ hN').mpr (by linarith only [h₀,hh]))

theorem penalized (hC : 1 ≤ C) (r : Ready d (jointSmall C/10000))
    (hN : 1 ≤ N n d) (e : Supersolution G l p) {s : ℝ} (hs : Scale d s)
    (hprop : JointProperty d (jointKappa C) n G) (hβ : BetaDegree C d)
    (hin : ∀ i ∈ H, power d (-(jointSmall C/10000))/2 ≤ p i)
    (hH : (H.card:ℝ) ≤ 10*N n d*L d) (hb : 0.986*L d ≤ B d H p)
    (hv : ((violations d (jointSmall C/10000) G H p).card:ℝ) ≤
      2*(y d (jointSmall C/10000)*N n d)) :
    let y₀ := y d (jointSmall C/10000)
    let b := log l-max 0 (M d H p-√y₀)
    0.48 ≤ h b ∧ B d H p ≤ h b*s+power d (-jointKappa C/3)+2*y₀ := by
  intro y₀ b
  let V := violations d (jointSmall C/10000) G H p
  let U := H \ V
  let S := U.filter fun i => jointSmall C < p i
  let T := U \ S
  let q := fun i => z l (p i)-max 0 (M d H p-√y₀)
  have hq (i : Fin n) : h (b-q i) = p i := by
    unfold b q
    rw [sub_sub_sub_cancel_right,e.logistic]
  have hu : U ⊆ H := sdiff_subset
  have hs₁ : S ⊆ U := filter_subset _ _
  have ht : T ⊆ H := sdiff_subset.trans hu
  have hST : Disjoint S T := disjoint_sdiff
  have hU : S ∪ T = U := union_sdiff_of_subset hs₁
  have hp (i : Fin n) (hi : i ∈ S) : jointSmall C ≤ p i := (mem_filter.mp hi).2.le
  have hm (i : Fin n) (hi : i ∈ T) : p i ≤ 2*jointSmall C := by
    obtain ⟨hh,hnot⟩ := mem_sdiff.mp hi
    have h₀ : p i ≤ jointSmall C := le_of_not_gt (fun ht => hnot (mem_filter.mpr ⟨hh,ht⟩))
    linarith [(e.sites i).1]
  have hl : exp b ≤ 1.05 := by
    refine (exp_le_exp.mpr (sub_le_self (log l) (le_max_left (0:ℝ) (M d H p-√y₀)))).trans ?_
    rw [exp_log e.activity]
    exact e.bounded
  have hz (i : Fin n) (hi : i ∈ U) : jointSmall C*(∑ j ∈ S, adjacencyEntry G i j) ≤ q i := by
    refine shifted e i (hs₁.trans hu) hp (not_lt.mp (fun h => ?_))
    exact (mem_sdiff.mp hi).2 (mem_filter.mpr ⟨hu hi,h⟩)
  have hc := joint_cross_degree S T (d:=d) (G:=G) (fun i hi =>
    hβ _ _ _ hl ((hin i (ht hi)).trans_eq (hq i).symm) (hz i (sdiff_subset hi)))
  have h₁ := (joint_field_profile hprop r.hd r.logbig hN hs hC hl S T hST q
    (fun i hi => hz i (hs₁ hi)) (fun i hi => (hp i hi).trans_eq (hq i).symm)
    (fun i hi => (hq i).trans_le (hm i hi)) hc
    (by simp only [hq]; exact trim_T hC hN ht hH hm)).2
  simp only [hq,high_mass S T hST hU] at h₁
  have h₂ : B d H p ≤ B d U p+2*y₀ := trim_mass e hN (show V ⊆ H from filter_subset _ _) hv
  have hy : y₀ ≤ 1 := rpow_le_one_of_one_le_of_nonpos r.one (by linarith [r.pos])
  obtain ⟨_,h₃,_,h₄⟩ := h₁ (by linarith only [h₂,hb,hy,r.logbig])
  exact ⟨h₃,h₂.trans (add_le_add h₄ le_rfl)⟩
end Supersolution
end
end Transition.Field
#print axioms Transition.Field.Supersolution.large_profile_whp
#print axioms Transition.Field.Supersolution.penalized
