import Transition.ColorMGF
import Transition.LayerProbability

namespace Transition
noncomputable section
open Classical Finset Real
variable {n d : ℕ}

def matchedStubs (S T : Finset (Fin n)) (p : Pairing n d) : Finset (Stub n d) :=
  univ.filter fun x => x.1 ∈ S ∧ (p.val x).1 ∈ T

theorem matchedStubs_symm (S T : Finset (Fin n)) (p : Pairing n d) :
    (matchedStubs S T p).card = (matchedStubs T S p).card := by
  apply card_bij (fun x _ => p.val x)
  · intro x hx
    simp only [matchedStubs,mem_filter,mem_univ,true_and] at hx ⊢
    rw [p.property.1 x]
    exact hx.symm
  · exact fun _ _ _ _ he => p.property.1.injective he
  · intro y hy
    refine ⟨p.val y,?_,p.property.1 y⟩
    simp only [matchedStubs,mem_filter,mem_univ,true_and] at hy ⊢
    rw [p.property.1 y]
    exact hy.symm

def jointColor (S T : Finset (Fin n)) (x : Stub n d) : Fin 3 :=
  if x.1 ∈ S then 0 else if x.1 ∈ T then 1 else 2

theorem jointColor_mem_S (S T : Finset (Fin n)) (x : Stub n d) :
    jointColor S T x = 0 ↔ x.1 ∈ S := by
  unfold jointColor
  split_ifs <;> simp_all

theorem jointColor_mem_T {S T : Finset (Fin n)} (h : Disjoint S T) (x : Stub n d) :
    jointColor S T x = 1 ↔ x.1 ∈ T := by
  unfold jointColor
  split_ifs with hs ht
  · exact iff_of_false (by decide) (disjoint_left.mp h hs)
  · simp [ht]
  · exact iff_of_false (by decide) ht

def jointScore (a b : ℝ) (i j : Fin 3) : ℝ :=
  if i = 0 ∧ j = 0 then a
  else if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) then b
  else 0

theorem jointScore_symm (a b : ℝ) (i j : Fin 3) : jointScore a b i j = jointScore a b j i := by
  have h₁ : (i = 0 ∧ j = 0) ↔ (j = 0 ∧ i = 0) := and_comm
  have h₂ : ((i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0)) ↔
      ((j = 0 ∧ i = 1) ∨ (j = 1 ∧ i = 0)) := by tauto
  simp only [jointScore,h₁,h₂]

theorem jointScore_counts (S T : Finset (Fin n)) (h : Disjoint S T) (p : Pairing n d) (a b : ℝ) :
    colorScore (jointColor S T) (jointScore a b) (pairingEquiv n d p) =
      a * ((matchedStubs S S p).card:ℝ)/2 + b*(matchedStubs S T p).card := by
  have hpos (x : Stub n d) : (jointColor S T x = 0 ∧ jointColor S T (p.val x) = 0) ↔
      x ∈ matchedStubs S S p := by
    simp [jointColor_mem_S,matchedStubs]
  have hst (x : Stub n d) : (jointColor S T x = 0 ∧ jointColor S T (p.val x) = 1) ↔
      x ∈ matchedStubs S T p := by
    simp [jointColor_mem_S,jointColor_mem_T h,matchedStubs]
  have hts (x : Stub n d) : (jointColor S T x = 1 ∧ jointColor S T (p.val x) = 0) ↔
      x ∈ matchedStubs T S p := by
    simp [jointColor_mem_S,jointColor_mem_T h,matchedStubs]
  have hsum :
      (∑ x, jointScore a b (jointColor S T x) (jointColor S T (p.val x))) =
        (∑ x, if x ∈ matchedStubs S S p then a else 0) +
        (∑ x, if x ∈ matchedStubs S T p then b else 0) +
        (∑ x, if x ∈ matchedStubs T S p then b else 0) := by
    rw [← sum_add_distrib,← sum_add_distrib]
    apply sum_congr rfl
    intro x _
    simp only [jointScore,hpos,hst,hts]
    unfold matchedStubs
    simp only [mem_filter,mem_univ,true_and]
    have h₁ : x.1 ∈ S → x.1 ∉ T := fun hm => disjoint_left.mp h hm
    have h₂ : (p.val x).1 ∈ S → (p.val x).1 ∉ T := fun hm => disjoint_left.mp h hm
    split_ifs <;> simp_all
  unfold colorScore
  simp only [pairingEquiv_apply,hsum]
  simp only [← sum_filter,sum_const,nsmul_eq_mul]
  have hcard (U V : Finset (Fin n)) :
      univ.filter (· ∈ matchedStubs U V p) = matchedStubs U V p := by ext x; simp
  simp only [hcard,matchedStubs_symm T S p]
  ring

theorem joint_color_mass (u : Fin 3 → ℝ) (a b : ℝ) :
    (∑ c : Fin 3 × Fin 3, u c.1*u c.2 * exp (jointScore a b c.1 c.2)) =
      (∑ i, u i)^2 + (exp a-1)*u 0^2 + 2*(exp b-1)*u 0*u 1 := by
  simp [Fintype.sum_prod_type,Fin.sum_univ_succ,jointScore]
  ring

theorem joint_colorCount {C : Type} [Fintype C] {f : Stub n d → C} {c : C} (S : Finset (Fin n))
    (h : ∀ x, f x = c ↔ x.1 ∈ S) :
    colorCount f c = S.card*d := by
  let e : {x : Stub n d // f x = c} ≃ {i // i ∈ S} × Fin d :=
    ⟨fun x => (⟨x.val.1,(h x.val).mp x.property⟩,x.val.2),
      fun x => ⟨(x.1.val,x.2),(h _).mpr x.1.property⟩,fun _ => rfl,fun _ => rfl⟩
  exact (Fintype.card_congr e).trans (by rw [Fintype.card_prod,Fintype.card_coe,Fintype.card_fin])

theorem jointAverage_equiv {A B : Type*} [Fintype A] [Fintype B]
    (e : B ≃ P8Hardcore.Pairing A) (f : A → Fin 3) (q : Fin 3 → Fin 3 → ℝ) :
    (∑ p : B, exp (colorScore f q (e p))) / Fintype.card B = averageColorScore f q := by
  unfold averageColorScore
  exact congrArg₂ (· / ·) (Fintype.sum_equiv e _ _ (fun _ => rfl))
    (congrArg (fun m : ℕ => (m:ℝ)) (Fintype.card_congr e))

set_option maxHeartbeats 900000 in
theorem jointAverage_eq (S T : Finset (Fin n)) (hST : Disjoint S T) (a b : ℝ) :
    (∑ p : Pairing n d,
      exp (a*((matchedStubs S S p).card:ℝ)/2+b*(matchedStubs S T p).card)) /
        Fintype.card (Pairing n d) =
      averageColorScore (jointColor (d:=d) S T) (jointScore a b) := by
  calc
    _ = (∑ p : Pairing n d, exp
        (colorScore (jointColor S T) (jointScore a b) (pairingEquiv n d p))) /
          Fintype.card (Pairing n d) := by
      exact congrArg (· / (Fintype.card (Pairing n d):ℝ))
        (sum_congr rfl fun p _ => congrArg exp (jointScore_counts S T hST p a b).symm)
    _ = _ := jointAverage_equiv (pairingEquiv n d) (jointColor S T) (jointScore a b)

set_option maxHeartbeats 2000000 in
theorem joint_mgf (S T : Finset (Fin n)) (hST : Disjoint S T)
    (a b : ℝ) (hn : 0 < n) (hd : 0 < d) (hnd : Even (n*d)) :
    (∑ p : Pairing n d,
      exp (a*((matchedStubs S S p).card:ℝ)/2+b*(matchedStubs S T p).card)) /
        Fintype.card (Pairing n d) ≤
      ((n:ℝ)*d+1)^3 *
        exp ((exp a-1)*(S.card:ℝ)^2/(2*N n d)+(exp b-1)*S.card*T.card/N n d) := by
  let f := jointColor (d:=d) S T
  let u (c : Fin 3) := (colorCount f c:ℝ)/Fintype.card (Stub n d)
  have hc : Fintype.card (Stub n d) = n*d := by simp
  have h : averageColorScore f (jointScore a b) ≤
    ((Fintype.card (Stub n d):ℝ)+1)^Fintype.card (Fin 3) *
    (∑ c : Fin 3 × Fin 3, u c.1*u c.2*exp (jointScore a b c.1 c.2))^
      (Fintype.card (Stub n d)/2) :=
    pairing_color_mgf f (jointScore a b) (jointScore_symm a b) (by rwa [hc])
  have hsum : ∑ c, u c = 1 := by
    simp only [u,← sum_div,← Nat.cast_sum,sum_colorCount]
    exact div_self (by rw [hc]; positivity)
  have hpos (c : Fin 3) : 0 ≤ u c := by dsimp [u]; positivity
  have hmass := joint_color_mass u a b
  rw [hsum,one_pow] at hmass
  have hsafe : 0 ≤ 1 + (exp a-1)*u 0^2 + 2*(exp b-1)*u 0*u 1 := by
    rw [← hmass]
    exact sum_nonneg fun c _ => mul_nonneg (mul_nonneg (hpos _) (hpos _)) (exp_pos _).le
  have hu₀ : u 0 = S.card/n := by
    dsimp only [u]
    rw [hc,joint_colorCount S (jointColor_mem_S S T),Nat.cast_mul,Nat.cast_mul]
    exact mul_div_mul_right _ _ (Nat.cast_ne_zero.mpr hd.ne')
  have hu₁ : u 1 = T.card/n := by
    dsimp only [u]
    rw [hc,joint_colorCount T (jointColor_mem_T hST),Nat.cast_mul,Nat.cast_mul]
    exact mul_div_mul_right _ _ (Nat.cast_ne_zero.mpr hd.ne')
  have he : ((n*d/2:ℕ):ℝ) = (n:ℝ)*d/2 := by
    have he' : n*d/2*2 = n*d := by obtain ⟨k,hk⟩ := hnd; omega
    have he'' := congrArg (fun k : ℕ => (k:ℝ)) he'
    push_cast at he''
    linarith only [he'']
  have hE : ((n*d/2:ℕ):ℝ)*((exp a-1)*u 0^2+2*(exp b-1)*u 0*u 1) =
      (exp a-1)*(S.card:ℝ)^2/(2*N n d)+(exp b-1)*S.card*T.card/N n d := by
    rw [he,hu₀,hu₁,N]
    field_simp
    <;> ring
  rw [hmass,hc,Fintype.card_fin,Nat.cast_mul] at h
  rw [jointAverage_eq S T hST a b]
  refine h.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  rw [← hE,exp_nat_mul]
  apply pow_le_pow_left₀ hsafe
  rw [add_assoc,add_comm (1:ℝ)]
  exact Real.add_one_le_exp _

theorem pairingProb_joint_le (S T : Finset (Fin n)) (hST : Disjoint S T)
    (hn : 0 < n) (hd : 0 < d) (he : Even (n*d)) {a b : ℝ}
    (ha : a ≤ 0) (hb : b ≤ 0) (k : ℕ) (l : ℝ) :
    uniformFunctionPairingProb n d (fun p =>
      (matchedStubs S S p).card ≤ k ∧ ((matchedStubs S T p).card:ℝ) ≤ l) ≤
      ((n:ℝ)*d+1)^3 *
        exp ((exp a-1)*(S.card:ℝ)^2/(2*N n d)+(exp b-1)*S.card*T.card/N n d
          - a*(k:ℝ)/2-b*l) := by
  let F (p : Pairing n d) := exp (a*((matchedStubs S S p).card:ℝ)/2+b*(matchedStubs S T p).card)
  let A := exp (a*(k:ℝ)/2+b*l)
  refine (pairingProb_mono (test':=fun p => A ≤ F p) ?_).trans ?_
  · intro p hp
    exact exp_le_exp.mpr (add_le_add
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonpos_left (Nat.cast_le.mpr hp.1) ha) (by norm_num))
      (mul_le_mul_of_nonpos_left hp.2 hb))
  · refine (pairingProb_markov F (fun _ => (exp_pos _).le) (exp_pos _)).trans ?_
    refine (div_le_div_of_nonneg_right (joint_mgf S T hST a b hn hd he) (exp_pos _).le).trans_eq ?_
    rw [mul_div_assoc,← exp_sub]
    congr 2
    ring

end
end Transition
