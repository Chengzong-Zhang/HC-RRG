import Transition.RelaxedAnchorKL
namespace Transition.Relaxed
noncomputable section
open Real Finset Classical

variable {n m k : ℕ}

/-- Count the entire fiber, including the lower bound needed for the
two-sided overlap exponent in §3. -/
theorem overlap_size_eq (S : Finset (Fin n)) (hS : S.card = m) (hk : k ≤ m) :
    (overlapLayer m k S).card = m.choose k * (n-m).choose (m-k) := by
  refine le_antisymm (overlap_size S hS k) ?_
  let I := powersetCard k S ×ˢ powersetCard (m-k) (univ \ S)
  have ht : I.card = m.choose k * (n-m).choose (m-k) := by
    simp [I,card_product,card_powersetCard,card_sdiff (subset_univ S),hS]
  rw [← ht]
  let g := fun z : Finset (Fin n) × Finset (Fin n) => z.1 ∪ z.2
  have splitParts (z) (hz : z ∈ I) :
      S ∩ g z = z.1 ∧ g z \ S = z.2 ∧ Disjoint z.1 z.2 ∧
      z.1.card = k ∧ z.2.card = m-k := by
    obtain ⟨ha,hb⟩ := mem_product.mp hz
    obtain ⟨ha',ha''⟩ := mem_powersetCard.mp ha
    obtain ⟨hb',hb''⟩ := mem_powersetCard.mp hb
    have ht' {x} (h : x ∈ z.2) := (mem_sdiff.mp (hb' h)).2
    refine ⟨?_,?_,disjoint_left.mpr (fun _ h h' => ht' h' (ha' h)),ha'',hb''⟩
    · ext x
      simp only [g,mem_inter,mem_union]
      exact ⟨fun ⟨h,he⟩ => he.resolve_right (fun hz => ht' hz h),fun h => ⟨ha' h,Or.inl h⟩⟩
    · ext x
      simp only [g,mem_sdiff,mem_union]
      exact ⟨fun ⟨he,h⟩ => he.resolve_left (fun hz => h (ha' hz)),fun h => ⟨Or.inr h,ht' h⟩⟩
  apply card_le_card_of_injOn g
  · intro z hz
    obtain ⟨hs,_,hd,ha,hb⟩ := splitParts z hz
    refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _,?_⟩,by rw [hs,ha]⟩
    unfold g
    rw [card_union_of_disjoint hd,ha,hb,Nat.add_sub_of_le hk]
  intro z hz w hw h
  have hz' := splitParts z hz
  have hw' := splitParts w hw
  exact Prod.ext (by rw [← hz'.1,h,hw'.1]) (by rw [← hz'.2.1,h,hw'.2.1])

/-- Each ordered pair of m-sets receives the same mass. -/
def overlapLaw (n m k : ℕ) : ℝ :=
  (∑ S ∈ powersetCard m (univ : Finset (Fin n)), ((overlapLayer m k S).card:ℝ)) /
    (n.choose m:ℝ)^2

theorem overlapLaw_exact (hm : m ≤ n) (hk : k ≤ m) :
    overlapLaw n m k = ((m.choose k:ℝ)*(n-m).choose (m-k)) / n.choose m := by
  have ht : 0 < (n.choose m:ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hm)
  unfold overlapLaw
  rw [sum_congr (s₂ := powersetCard m (univ : Finset (Fin n))) rfl
    (g := fun _ => (m.choose k:ℝ)*(n-m).choose (m-k)) (fun S hS => by
      rw [overlap_size_eq S (mem_powersetCard.mp hS).2 hk,Nat.cast_mul])]
  rw [sum_const,nsmul_eq_mul,card_powersetCard,card_univ,Fintype.card_fin]
  field_simp
  ring

theorem overlapLaw_log_error (hn : 0 < n) (hm : 2*m ≤ n) (hk : k ≤ m) :
    0 < overlapLaw n m k ∧
    |Real.log (overlapLaw n m k) + (n:ℝ)*overlapCost (m/n) (k/n)| ≤
       6*(1+Real.log n) := by
  have h0 : m ≤ n := by omega
  have h1 : m-k ≤ n-m := by omega
  have h2 : 0 < (m.choose k:ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hk)
  have h3 : 0 < ((n-m).choose (m-k):ℝ) := Nat.cast_pos.mpr (Nat.choose_pos h1)
  have h4 : 0 < (n.choose m:ℝ) := Nat.cast_pos.mpr (Nat.choose_pos h0)
  rw [overlapLaw_exact h0 hk]
  refine ⟨by positivity,?_⟩
  rw [Real.log_div (by positivity) h4.ne',Real.log_mul h2.ne' h3.ne',abs_le]
  have hA := abs_le.mp (choose_main hk h0 hn)
  have hB := abs_le.mp (choose_main h1 (Nat.sub_le _ _) hn)
  have hC := abs_le.mp (choose_main h0 le_rfl hn)
  constructor <;> linarith [overlap_main hn hm hk]


/-- The four KL summands, including zero atoms at the edges of the
feasible range. -/
theorem overlapCost_eq_KL {p t : ℝ} (hp : 0 < p) (hu : p < 1) :
    overlapCost p t =
      t * Real.log (t/(p*p)) +
      (p-t) * Real.log ((p-t)/(p*(1-p))) +
      (p-t) * Real.log ((p-t)/((1-p)*p)) +
      (1-2*p+t) * Real.log ((1-2*p+t)/((1-p)*(1-p))) := by
  have hq : 0 < 1-p := by linarith
  have hl (z a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
      z * Real.log (z/(a*b)) = xlog z - z*(Real.log a + Real.log b) := by
    by_cases hz : z = 0
    · simp [hz,xlog]
    rw [Real.log_div hz (mul_pos ha hb).ne',Real.log_mul ha.ne' hb.ne',mul_sub]
    rfl
  rw [hl _ _ _ hp hp,hl _ _ _ hp hq,hl _ _ _ hq hp,hl _ _ _ hq hq]
  unfold overlapCost xlog
  ring

/-- §3, the overlap expansion has a uniform two-sided error all the way
through full overlap. -/
theorem overlap_expansion_error {p v : ℝ} (hp : 0 < p) (hu : p < 1/2)
    (hv : 0 ≤ v) (hv' : v ≤ 1) :
    |overlapCost p (p*v)/p - (v*(1-Real.log p) + xlog v + 2*xlog (1-v))| ≤ 4*p := by
  have h₀ := overlap_expansion hp hu.le hv
  have h₁ := xlog_one (show 0 ≤ 1-p by linarith)
  have hpos : 0 < 1-2*p+p*v := by linarith [mul_nonneg hp.le hv]
  have h₂ := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos hpos) hpos.le
  change xlog (1-2*p+p*v) ≤ _ at h₂
  have h₃ : (2*p-p*v)^2 ≤ (2*p)^2 :=
    pow_le_pow_left₀ (by nlinarith [mul_le_of_le_one_right hp.le hv'])
      (sub_le_self _ (mul_nonneg hp.le hv)) _
  rw [abs_le,le_sub_iff_add_le,le_div_iff₀ hp,sub_le_iff_le_add,div_le_iff₀ hp]
  constructor
  · linarith only [h₀,sq_nonneg p]
  rw [overlapCost,show p-p*v=p*(1-v) by ring,xlog_mul_pos hp,xlog_mul_pos hp,
    show xlog p=p*Real.log p from rfl]
  linarith only [h₁,h₂,h₃]

end
end Transition.Relaxed
#print axioms Transition.Relaxed.overlapLaw_log_error
#print axioms Transition.Relaxed.overlapCost_eq_KL
#print axioms Transition.Relaxed.overlap_expansion_error
