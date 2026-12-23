import Transition.EscapeRestUnion
import Transition.GeometryVacancyScale

namespace Transition.EscapeMarks
noncomputable section
open Real Finset Classical Filter
variable {n d : ℕ} {s : ℝ}

def lowVertices (d : ℕ) (G : P8Hardcore.Graph n) (S H : Finset (Fin n)) :=
  (univ \ S).filter fun v =>
    ((S \ H).filter fun u => G.Adj v u).card < 3*⌊0.001*L d⌋₊

def RestConclusion (d : ℕ) (s : ℝ) (n : ℕ) (G : P8Hardcore.Graph n) : Prop :=
  ∀ S : P8Hardcore.State G, ⌊(s-(d:ℝ)^(-0.33:ℝ))*N n d⌋₊ ≤ S.val.card →
  ∀ H ⊆ S.val, (H.card:ℝ)/N n d ≤ 0.06*L d →
    ((lowVertices d G S.val H).card:ℝ) ≤ ((H.card:ℝ)/N n d/3+(d:ℝ)^(-0.202:ℝ))*N n d

def restFailure (d : ℕ) (s : ℝ) (n : ℕ) (p : Pairing n d) :=
  ∃ h ∈ range (n+1), ∃ y ∈ range (n+1), sized n d (floorSize s n d) h y p

theorem neg_pow (hd : 0 < d) (a : ℝ) :
    (d:ℝ)^(-a) = exp (-a*L d) := by
  rw [Real.rpow_def_of_pos (by positivity),L,mul_comm]

theorem rest_witness (hd : 0 < d) (hL : 0 < L d) (p : SimpleFunctionPairing n d)
    (hf : ¬ RestConclusion d s n (graphOfPairing p).val) :
    restFailure d s n p.val := by
  unfold RestConclusion at hf
  push_neg at hf
  obtain ⟨S,hm,H,_,hh,hy⟩ := hf
  rw [neg_pow hd] at hm hy
  obtain ⟨T,hT,ht⟩ := exists_subset_card_eq hm
  let J := H ∩ T
  let Y := lowVertices d (graphOfPairing p).val S.val H
  have hJ : (J.card:ℝ) ≤ H.card := Nat.cast_le.mpr (card_le_card inter_subset_left)
  have hnY (A : Finset (Fin n)) : A.card ≤ n := by simpa using card_le_univ A
  have hn : 0 < n := by
    by_contra! h
    have hz : n = 0 := Nat.eq_zero_of_le_zero h
    have hz' : N n d = 0 := by rw [N,hz]; simp
    rw [hz',mul_zero] at hy
    exact (not_lt_of_ge (Nat.cast_nonpos.mpr (Nat.eq_zero_of_le_zero ((hnY Y).trans h)))) hy
  have hN : 0 < N n d := by unfold N; positivity
  have hy' : (H.card:ℝ)/3+eps d*N n d < Y.card := by
    rw [add_mul,div_right_comm,div_mul_cancel₀ _ hN.ne'] at hy
    exact hy
  have he : 0 ≤ eps d*N n d := mul_nonneg (exp_nonneg _) hN.le
  refine ⟨J.card,mem_range.mpr (Nat.lt_succ_of_le (hnY J)),
    Y.card,mem_range.mpr (Nat.lt_succ_of_le (hnY Y)),
    hJ.trans ((div_le_iff₀ hN).mp hh),by linarith,
    by linarith [Nat.cast_nonneg (α:=ℝ) H.card],
    T,mem_powersetCard.mpr ⟨subset_univ _,ht⟩,J,
    mem_powersetCard.mpr ⟨inter_subset_right,rfl⟩,Y,
    mem_powersetCard.mpr ⟨subset_univ _,rfl⟩,
    (noInternalPairs_graph p T).mpr (S.property.mono fun _ h => hT h),?_,?_⟩
  · intro i hi
    exact mem_sdiff.mpr ⟨mem_univ _,fun hi' =>
      (mem_sdiff.mp (mem_filter.mp hi).1).2 (hT hi')⟩
  · intro i hi
    rw [hits_graph]
    have hsub : T \ J ⊆ S.val \ H := by
      intro u hu
      obtain ⟨h₁,h₂⟩ := mem_sdiff.mp hu
      exact mem_sdiff.mpr ⟨hT h₁,fun h => h₂ (mem_inter.mpr ⟨h,h₁⟩)⟩
    have hb := lt_of_le_of_lt (card_le_card (filter_subset_filter
      (fun u => (graphOfPairing p).val.Adj i u) hsub)) (mem_filter.mp hi).2
    have hb' := Nat.cast_lt (α:=ℝ) |>.mpr hb
    rw [Nat.cast_mul,Nat.cast_ofNat] at hb'
    linarith only [hb',Nat.floor_le (by positivity : 0 ≤ 0.001*L d)]

theorem rest_failure_bound (hn : 0 < n) (hd : 0 < d) (he : Even (n*d)) (hs : Scale d s)
    (hL : 100000000 ≤ L d) (hbig : 2*L d < (d:ℝ))
    (hN : 1 ≤ exp (-0.33*L d)*N n d) :
    uniformFunctionPairingProb n d (restFailure d s n) ≤
      ((n:ℝ)*d+1)^8 * exp (-(0.01*L d*eps d/d)*n) := by
  have hr := restRange hn hd hs hL hbig hN
  let I := range (n+1)
  let q := ((n:ℝ)*d+1)^6 * exp (-(0.01*L d*eps d*N n d))
  have hbound := union_fixed I
    (fun h p => ∃ y ∈ I, sized n d (floorSize s n d) h y p) (q:=I.card*q)
    (fun h _ => union_fixed I (sized n d (floorSize s n d) h) (q:=q)
      (fun y _ => sized_bound hn hd he hs (by linarith) hN hr h y))
  refine hbound.trans ?_
  have hI : (I.card:ℝ) ≤ n*(d:ℝ)+1 := by
    simp only [I,card_range,Nat.cast_add,Nat.cast_one]
    exact add_le_add (by exact_mod_cast Nat.le_mul_of_pos_right n hd) le_rfl
  rw [← mul_assoc,← sq]
  refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) hI 2)
    (show 0 ≤ q by unfold q; positivity)).trans_eq ?_
  unfold q N
  rw [← mul_assoc,← pow_add,show -(0.01*L d*eps d*(n/d)) = -(0.01*L d*eps d/d)*n by ring]

theorem rest_whp (hd : 0 < d) (hs : Scale d s)
    (hL : 100000000 ≤ L d) (hbig : 2*L d < (d:ℝ)) :
    P8Hardcore.WithHighProbabilityDegree d (RestConclusion d s) := by
  have hl : 0 < L d := by linarith
  apply function_pairing_whp d _ (restFailure d s) (fun _ p => rest_witness hd hl p)
  intro ε hε
  have ha : 0 < 0.01*L d*eps d/d := by unfold eps; positivity
  have hx : 0 < exp (-0.33*L d)/d := by positivity
  filter_upwards [eventually_gt_atTop (0:ℕ),Vacancy.degree_decay d 8 ha hε,
    (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually (eventually_ge_atTop (1/(exp (-0.33*L d)/d)))]
    with n hn hdec hn' he
  have hh := (div_le_iff₀ hx).mp hn'
  refine (rest_failure_bound hn hd he hs hL hbig ?_).trans hdec
  unfold N
  exact hh.trans_eq (by ring)

theorem rest_conclusion_proved :
    ∀ᶠ d in atTop, ∀ s, Scale d s →
      P8Hardcore.WithHighProbabilityDegree d (RestConclusion d s) := by
  filter_upwards [large_degree] with d hd s hs
  refine rest_whp hd.1 hs hd.2 ?_
  have hl : 100000000 ≤ L d := hd.2
  have h := Real.add_one_le_exp (L d/2)
  have hh := pow_le_pow_left₀ (by linarith : 0 ≤ L d/2+1) h 2
  rw [← exp_nat_mul,Nat.cast_ofNat,show 2*(L d/2) = L d by ring,
    show exp (L d) = (d:ℝ) from exp_log (Nat.cast_pos.mpr hd.1)] at hh
  nlinarith

end
end Transition.EscapeMarks
#print axioms Transition.EscapeMarks.rest_conclusion_proved
