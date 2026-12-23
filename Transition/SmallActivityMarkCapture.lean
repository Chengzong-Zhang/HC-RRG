import Transition.SmallActivityTruncate
import Transition.SmallActivityMarkAverage
import Transition.SmallActivityMarkGeometry
namespace Transition.RandomMark
open P8Hardcore Finset Real
noncomputable section
open Classical
set_option maxHeartbeats 950000
variable {n : ℕ} {θ : ℝ}
open Local Smooth Relative
variable (G : Graph n) (u : Fin n → ℝ) (f : State G → ℝ)
open Part
variable {s k r q L d : ℕ} {b P D₀ η ζ m : ℝ}

def Cheap (G : Graph n) (r : ℕ) (ζ m b : ℝ) (M B : Finset (Fin n)) :=
  pseudo G B ∧ ((B.card:ℝ) ≤ b*M.card) ∧ B ⊆ W G r M ∧
    (((W G r M \ B).card:ℝ) ≤ 2*ζ*b*M.card ∨ (B = ∅ ∧ m ≤ b*M.card))

theorem cheap_exists (hq : 0 < q) {O : Oracle q n} {R : ℕ} (ho : Valid G O R η ζ)
    (hg : Amp.Balls G R) (hs : Amp.SparseTo G η m) (hd : DegreeLE G d) (hz : 0 ≤ ζ)
    (hb : ((d:ℝ)+1)^r ≤ b) (M : Finset (Fin n)) :
    ∃ B, Cheap G r ζ m b M B := by
  have hc := (W_card G hd r M).trans (mul_le_mul_of_nonneg_right hb (Nat.cast_nonneg _))
  by_cases h : ((W G r M).card:ℝ) ≤ m
  · obtain ⟨B,hs,hp,he⟩ := selected_layer G hq ho hg hs (W G r M) h
    exact ⟨B,hp,(Nat.cast_le.mpr (card_le_card hs)).trans hc,hs,
      Or.inl (he.trans ((mul_le_mul_of_nonneg_left hc (by positivity : 0 ≤ 2*ζ)).trans_eq
        (mul_assoc _ _ _).symm))⟩
  exact ⟨∅,fun x => False.elim ((show x.val ∉ (∅ : Finset (Fin n)) by simp only [not_mem_empty,not_false_eq_true]) x.property),(by rw [card_empty,Nat.cast_zero];exact (Nat.cast_nonneg _).trans hc),empty_subset _,Or.inr ⟨rfl,(le_of_not_ge h).trans hc⟩⟩

theorem scores_mono (X : State G) {A B : Finset (Fin n)} (hs : A ⊆ B) :
    scoreSum G u f X A ≤ scoreSum G u f X B :=
  sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => sq_nonneg _)

theorem scores_le (X : State G) (h : ∀ i, score G u f X i ^ 2 ≤ D₀) (B : Finset (Fin n)) :
    scoreSum G u f X B ≤ D₀*B.card :=
  (sum_le_sum (s:=B) fun i _ => h i).trans_eq (by rw [sum_const,nsmul_eq_mul,mul_comm])

theorem capture (X : State G) (hv : ∀ i, score G u f X i ^ 2 ≤ D₀)
    (hD : 0 ≤ D₀) (hb : 0 ≤ b) (hz : 0 ≤ ζ) (hm : 0 < m) (hs : s ≤ r)
    {M B : Finset (Fin n)} (h : Cheap G r ζ m b M B) :
    scoreSum G u f X (W G s M) ≤ scoreSum G u f X B + D₀*(2*ζ*b)*M.card +
      (b/m)*(Q G u f X*M.card) := by
  have hp : 0 ≤ Q G u f X := sum_nonneg fun _ _ => sq_nonneg _
  have hp' : 0 ≤ scoreSum G u f X B := sum_nonneg fun _ _ => sq_nonneg _
  rcases h.2.2.2 with hc | ⟨_,hc⟩
  · refine le_trans (scores_mono G u f X (W_mono G hs M)) (le_add_of_le_of_nonneg ?_ (by positivity))
    have he : scoreSum G u f X (W G r M \ B) + scoreSum G u f X B =
        scoreSum G u f X (W G r M) := sum_sdiff h.2.2.1
    have hh := (scores_le G u f X hv _).trans (mul_le_mul_of_nonneg_left hc hD)
    linarith only [he,hh]
  have hh : scoreSum G u f X (W G s M) ≤ Q G u f X := scores_mono G u f X (subset_univ _)
  refine hh.trans (le_add_of_nonneg_of_le (by positivity) ?_)
  have hh' : 1 ≤ b*M.card/m := (one_le_div hm).mpr hc
  exact (le_mul_of_one_le_right hp hh').trans_eq (by ring)

theorem rim_score (hd : DegreeLE G d) (X : State G)
    (hv : ∀ i, score G u f X i ^ 2 ≤ D₀) (hD : 0 ≤ D₀) (hb : 0 ≤ b) (hz : 0 ≤ ζ)
    (hk : L+1 ≤ k) (hr : k ≤ r)
    {M B : Finset (Fin n)} (h : Cheap G r ζ m b M B) :
    scoreSum G u f X (rim G B L) + scoreSum G u f X (W G (r-k) M) ≤
      scoreSum G u f X (W G (r+k) M) + D₀*((d:ℝ)+1)^k*(2*ζ*b)*M.card := by
  let F := scoreSum G u f X
  let T := W G (r+k) M \ W G (r-k) M
  let A := W G k (W G r M \ B)
  have he : F T + F (W G (r-k) M) = F (W G (r+k) M) := sum_sdiff (W_mono G (by omega) M)
  rcases h.2.2.2 with hc|⟨rfl,_⟩
  · have h1 := rim_subset G M B h.2.2.1 hk
    rw [if_neg (not_lt.mpr hr),union_empty] at h1
    have h2 : F (rim G B L) ≤ F (T ∪ A) := scores_mono G u f X h1
    have h3 : F (T ∪ A) + F (T ∩ A) = F T + F A := sum_union_inter
    have h4 : 0 ≤ F (T ∩ A) := sum_nonneg fun _ _ => sq_nonneg _
    have h5 : F A ≤ D₀*(((d:ℝ)+1)^k*(2*ζ*b*M.card)) :=
      (scores_le G u f X hv A).trans (mul_le_mul_of_nonneg_left
        ((W_card G hd k _).trans (mul_le_mul_of_nonneg_left hc (by positivity))) hD)
    change F _ + F _ ≤ F _ + _
    linarith only [he,h2,h3,h4,h5]
  have h0 : rim G (∅ : Finset (Fin n)) L = ∅ := by ext i;simp [Smooth.rim,Part.N]
  rw [h0,scoreSum,sum_empty,zero_add]
  exact le_add_of_le_of_nonneg (scores_mono G u f X (W_mono G (by omega) M)) (by positivity)
end
end Transition.RandomMark
#print axioms Transition.RandomMark.capture
#print axioms Transition.RandomMark.rim_score
namespace Transition.RandomMark
open P8Hardcore Finset Real
noncomputable section
open Classical
set_option maxHeartbeats 950000
variable {n : ℕ} {θ : ℝ}
open Local Smooth Relative
variable (G : Graph n) (u : Fin n → ℝ) (f : State G → ℝ)
open Part
variable {s k r q L d N₀ : ℕ} {b P D₀ η ζ m : ℝ}

theorem shell (hu : ∀ i, 0 < u i) (hf : ∀ X, 0 < f X) (hs : Admissible G u f θ)
    (hA : 0 < A G u f) (hn : 1 < (N₀:ℝ)*θ) (s k : ℕ) :
    ∃ r, s+k ≤ r ∧ r ≤ s+2*N₀*k ∧
      U G u f θ (W G (r+k)) ≤ U G u f θ (W G (r-k)) + θ*A G u f := by
  by_contra! hh
  let w r := U G u f θ (W G r)
  have he (l : ℕ) (hl : l ≤ N₀) : (l:ℝ)*θ*A G u f ≤ w (s+2*l*k) := by
    induction l with
    | zero => simpa only [Nat.cast_zero,zero_mul] using (U_range G u f hu hf hs (W G (s+2*0*k))).1
    | succ l ih =>
      let r := s+2*l*k+k
      have h1 : s+k ≤ r := by unfold r;omega
      have h2 : r+k = s+2*(l+1)*k := by unfold r;ring
      have h3 : r ≤ s+2*N₀*k := (Nat.le_add_right _ k).trans (h2.le.trans
        (Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 hl)) _))
      have hx : w (r-k) + θ*A G u f < w (r+k) := hh r h1 h3
      rw [h2,show r-k=s+2*l*k by unfold r;omega] at hx
      rw [Nat.cast_succ,add_mul,one_mul,add_mul]
      exact (add_le_add (ih (by omega)) le_rfl).trans hx.le
  exact (not_le_of_gt (lt_mul_of_one_lt_left hA hn))
    ((he N₀ le_rfl).trans (U_range G u f hu hf hs _).2)

theorem layer_capture (hu : ∀ i, 0 < u i) (hf : ∀ X, 0 < f X)
    (ha : Admissible G u f θ) (hd : DegreeLE G d) (hv : ∀ X i, score G u f X i ^ 2 ≤ D₀)
    (hD : 0 ≤ D₀) (hb : 0 ≤ b) (hz : 0 ≤ ζ) (hm : 0 < m)
    (hk : L+1 ≤ k) (hr : s+k ≤ r)
    (B : Finset (Fin n) → Finset (Fin n)) (hc : ∀ M, Cheap G r ζ m b M (B M)) :
    U G u f θ (W G s) ≤ U G u f θ B + D₀*(2*ζ*b)*(θ*A G u f) + (b/m)*(θ*second G u f) ∧
    U G u f θ (layer G L B) + U G u f θ (W G (r-k)) ≤
      U G u f θ (W G (r+k)) + D₀*((d:ℝ)+1)^k*(2*ζ*b)*(θ*A G u f) := by
  have h1 := avg_mono G u f hu θ (fun X M =>
    capture G u f X (hv X) hD hb hz hm (show s ≤ r by omega) (hc M))
  have h2 := avg_mono G u f hu θ (fun X M =>
    rim_score G u f hd X (hv X) hD hb hz hk (show k ≤ r by omega) (hc M))
  simp only [avg_add,avg_mul G u f θ (D₀*(2*ζ*b)),avg_mul G u f θ (b/m),
    avg_mul G u f θ (D₀*((d:ℝ)+1)^k*(2*ζ*b)),avg_card G u f hu hf ha,
    avg_card_Q G u f ha] at h1 h2
  simp only [U_eq]
  exact ⟨h1,h2⟩
end
end Transition.RandomMark
#print axioms Transition.RandomMark.shell
#print axioms Transition.RandomMark.layer_capture
namespace Transition.RandomMark
open P8Hardcore Finset Real
noncomputable section
open Classical
set_option maxHeartbeats 950000
variable {n : ℕ} {θ : ℝ}
open Local Smooth Relative
variable (G : Graph n) (u : Fin n → ℝ) (f : State G → ℝ)
open Part
variable {s k r q L d N₀ : ℕ} {b P C D₀ η ζ m α : ℝ}

def markConst (d k : ℕ) (P C D₀ : ℝ) :=
  8*P*(1+D₀*((d:ℝ)+1)^k)+baseError P C+16*C+D₀+1

theorem finite_bound (hu : ∀ i, 0 < u i) (hf : ∀ X, 0 < f X)
    (ha : Admissible G u f θ) (hd : DegreeLE G d) (hv : ∀ X i, score G u f X i ^ 2 ≤ D₀)
    (hD : 0 ≤ D₀) (hA : 0 < A G u f)
    (t : State G → ℝ) (ht : Equation G u f t)
    (hsm : Smoothing G u L P) (hP : 0 ≤ P) (hC : 0 ≤ C) (hα : 0 ≤ α)
    (hr : RatioUpper G f C) (hj : J G u f ≤ C*A G u f)
    (he : ∀ X i (hi : Available G X i), |t (insertState G X i hi) - t X| ≤ 2*C*α)
    (hk : L+1 ≤ k) (hn : 1 < (N₀:ℝ)*θ) (hb : b = ((d:ℝ)+1)^(s+2*N₀*k))
    (hz : 0 ≤ ζ) (hz' : 2*ζ*b = 1) (hm : 0 < m)
    (hq : 0 < q) {O : Oracle q n} {R : ℕ} (ho : Valid G O R η ζ)
    (hg : Amp.Balls G R) (hsp : Amp.SparseTo G η m)
    (hsmall : b*α ≤ 1) (hsq : b/m*second G u f ≤ A G u f) :
    U G u f θ (W G s) ≤ markConst d k P C D₀ * θ * A G u f := by
  obtain ⟨r,hs,hr',h1⟩ := shell G u f hu hf ha hA hn s k
  have hb' : ((d:ℝ)+1)^r ≤ b := (pow_le_pow_right₀
    (le_add_of_nonneg_left (Nat.cast_nonneg _)) hr').trans_eq hb.symm
  have hb0 : 0 ≤ b := le_trans (by positivity) hb'
  choose B hB using cheap_exists G hq ho hg hsp hd hz hb'
  obtain ⟨h2,h3⟩ := layer_capture G u f hu hf ha hd hv hD hb0 hz hm hk hs B hB
  have h4 := layer_bound G u f t hu hf ht ha hsm hP hC hα hr hj he B
    (fun M => ⟨(hB M).1,(hB M).2.1⟩)
  rw [hz',mul_one] at h2 h3
  have hθ := ha.1
  have h5 : U G u f θ (layer G L B) ≤ (1+D₀*((d:ℝ)+1)^k)*(θ*A G u f) := by
    linarith only [h1,h3]
  have h6 := mul_le_mul_of_nonneg_left h5 (by positivity : 0 ≤ 8*P)
  have h7 := mul_le_mul_of_nonneg_right hsmall (by positivity : 0 ≤ 16*C*θ*A G u f)
  have h8 := mul_le_mul_of_nonneg_left hsq hθ
  unfold markConst
  linarith only [h2,h4,h6,h7,h8]

theorem scoreBound (hu : ∀ i, 0 < u i) (hu' : ∀ i, u i ≤ 1.05)
    (hf : ∀ X, 0 < f X) (hr : RatioUpper G f C) (hC : 1 ≤ C)
    (X : State G) (i : Fin n) :
    score G u f X i ^ 2 ≤ 2*C^2 := by
  rw [score,Angle.relative,div_pow,Amp.scaled_sq G u _ hu,birthGradient]
  by_cases hi : Available G X i
  · let y := f (insertState G X i hi)
    have hx := hf X
    have hy : 0 < y := hf _
    have hh : y/f X ≤ C := hr X i hi
    have ha : |y/f X-1| ≤ C := abs_le.mpr ⟨by linarith [div_pos hy hx],by linarith⟩
    rw [dif_pos hi,mul_div_assoc,← div_pow,sub_div,div_self hx.ne',← sq_abs (y/f X-1)]
    exact mul_le_mul (by linarith [hu' i]) (pow_le_pow_left₀ (abs_nonneg _) ha 2)
      (sq_nonneg _) (by norm_num)
  simp only [dif_neg hi,zero_pow (by decide : 2 ≠ 0),mul_zero,zero_div]
  positivity
end
end Transition.RandomMark
#print axioms Transition.RandomMark.finite_bound
#print axioms Transition.RandomMark.scoreBound
namespace Transition.RandomMark
open P8Hardcore Finset Real
noncomputable section
open Classical
set_option maxHeartbeats 950000
variable {n : ℕ} {θ : ℝ}
open Local Smooth Relative
variable (G : Graph n) (u : Fin n → ℝ) (f : State G → ℝ)
open Part
variable {s d : ℕ} {D₀ C : ℝ}

def moment (s : ℕ) :=
  mean (tilt G u f) (fun X => ∑ i, score G u f X i ^ 2 * scoreSum G u f X (ball G s i))

theorem moment_repr (s : ℕ) :
    moment G u f s = ∑ i, atSet G u f (ball G s i) (fun X => score G u f X i) := by
  simp only [moment,atSet,mean,scoreSum,mul_sum]
  rw [sum_comm]

theorem W_repr (hs : Admissible G u f θ) (s : ℕ) :
    U G u f θ (W G s) = mean (tilt G u f) (fun X =>
      ∑ i, score G u f X i ^ 2 * (1-∏ j ∈ ball G s i, (1-θ*score G u f X j ^ 2))) := by
  rw [U_eq,avg,mean]
  refine sum_congr rfl fun X _ => ?_
  dsimp only [scoreSum]
  have he (M : Finset (Fin n)) : (∑ i ∈ W G s M, score G u f X i ^ 2) =
      ∑ i, if ¬ Disjoint M (ball G s i) then score G u f X i ^ 2 else 0 := by
    rw [← sum_filter]
    exact sum_congr (by ext i;simp [W_hit]) (fun _ _ => rfl)
  simp only [he,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [← mark_hit hs.1 (hs.2 X) (ball G s i),mul_sum,mul_sum]
  refine sum_congr rfl fun M _ => ?_
  by_cases h : Disjoint M (ball G s i) <;> simp [h,p] <;> ring

theorem lower_moment (hu : ∀ i, 0 < u i) (hs : Admissible G u f θ)
    (hd : DegreeLE G d) (hv : ∀ X i, score G u f X i ^ 2 ≤ D₀)
    (hD : 0 ≤ D₀) (hθ : θ*(D₀*((d:ℝ)+1)^s) ≤ 1) :
    θ * moment G u f s ≤ 2*U G u f θ (W G s) := by
  rw [W_repr G u f hs,moment,mean,mean,mul_sum,mul_sum]
  refine sum_le_sum fun X _ => ?_
  dsimp only
  rw [mul_left_comm θ,mul_left_comm (2:ℝ)]
  refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (sq_nonneg _) (hardCore_pos G u hu X).le)
  rw [mul_sum,mul_sum]
  refine sum_le_sum fun i _ => ?_
  have h1 : θ*scoreSum G u f X (ball G s i) ≤ 1 := by
    have h2 : ((ball G s i).card:ℝ) ≤ ((d:ℝ)+1)^s := by exact_mod_cast Spread.ball_card G hd i s
    exact (mul_le_mul_of_nonneg_left ((scores_le G u f X (hv X) _).trans
      (mul_le_mul_of_nonneg_left h2 hD)) hs.1).trans hθ
  rw [mul_left_comm θ,mul_left_comm (2:ℝ)]
  exact mul_le_mul_of_nonneg_left (mark_lower hs.1 (hs.2 X) _ h1) (sq_nonneg _)

theorem Ht_moment (hu : ∀ i, 0 < u i) (hf : ∀ X, 0 < f X)
    (hC : 0 ≤ C) (hr : RatioUpper G f C) (s : ℕ) :
    Trunc.Ht G u (birthGradient G f) s ≤ 2*moment G u f s+2*C*J G u f := by
  let v i X := score G u f X i
  let a i X := f X * v i X
  have he i X : a i X = √(u i) * birthGradient G f i X :=
    mul_div_cancel₀ _ (hf X).ne'
  rw [Trunc.Ht_ball,moment_repr,J,J_eq,mul_sum,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  refine le_trans ?_ (mark_transfer G u f hu hf hC hr (v i) (ball G s i)).1
  refine sum_le_sum fun j _ => ?_
  change _ ≤ siteCost G u (a i) j
  rw [Trunc.site_birth G u hu]
  refine sum_le_sum fun X _ => mul_le_mul_of_nonneg_left ?_ (hardCore_pos G u hu X).le
  dsimp only
  unfold diffTerm
  split
  · by_cases hj : Available G X j
    · simp only [birthGradient,dif_pos hj,he,← mul_sub,mul_pow,sq_sqrt (hu i).le]
      exact le_of_eq (by ring)
    simp [birthGradient,hj]
  exact mul_nonneg (hu j).le (sq_nonneg _)
end
end Transition.RandomMark
#print axioms Transition.RandomMark.lower_moment
#print axioms Transition.RandomMark.Ht_moment