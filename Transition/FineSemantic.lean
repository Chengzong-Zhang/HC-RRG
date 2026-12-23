import Transition.FineRoots
import Transition.FineSpec

namespace Transition.Relaxed
open Real Filter Finset P8Hardcore Native51
noncomputable section
open Classical

private theorem native_degree_proved : ∀ᶠ d : ℕ in atTop, nativeDegree d := by
  filter_upwards [thresholds_proved,ordered_thresholds] with d hs ho
  refine ⟨hs.1,fun s h => ?_⟩
  simpa only [critical_one,Native51.critical_zero] using ho s h

private theorem native_whp_of {d : ℕ} {A B : ∀ n, Graph n → Prop}
    (hA : WithHighProbabilityDegree d A) (h : ∀ n G, A n G → B n G) :
    nativeWhp d B := by
  intro ε hε
  obtain ⟨m,hm⟩ := hA (min ε (1/2)) (by positivity)
  refine ⟨m,fun n hn he hdn => ?_⟩
  have hp := hm n hn he hdn
  constructor
  · change 0 < Fintype.card (RegularGraph d n)
    by_contra! hz
    unfold uniformProb at hp
    rw [Nat.eq_zero_of_le_zero hz,Nat.cast_zero,div_zero] at hp
    linarith [min_le_right ε (1/2)]
  · exact ((sub_le_sub_left (min_le_left ε (1/2)) 1).trans hp).trans (prob_mono (h n))

private theorem profiles_of_layers (h : ShortLayers) : ShortAnchorProfiles := by
  obtain ⟨C,hC,h⟩ := h
  refine ⟨C,hC,?_⟩
  filter_upwards [h] with d hd
  refine whp_pair hd hd ?_
  intro n _ G hG _ s hs β
  exact ⟨fun ht => ((hG s hs β).1 ht).2,fun ht => ((hG s hs β).2 ht).2⟩

theorem lemma52_semantic_of (h : ShortLayers) : Lemma52Semantic := by
  obtain ⟨C,hC,hp⟩ := short_anchor_profiles_semantic_of (profiles_of_layers h)
  refine ⟨C,hC,eventually_atTop.mp ?_⟩
  filter_upwards [native_degree_proved,hp,anchors_from_short h] with d hd hG ha
  refine ⟨hd,native_whp_of (whp_and ha hG) ?_⟩
  intro n G hg s hs hscale σ
  have hS : Scale d s := ⟨hs,hscale⟩
  obtain ⟨S,hcard⟩ := (hg.1 s hS).2 σ
  refine ⟨⟨S.val,S.property,hcard⟩,?_⟩
  intro β ht T hT hsize
  have ht' : if σ then Turn d s β else RelaxTurn d s β := by
    cases σ
    · exact Native51.critical_zero.mp ht
    · exact critical_one.mp ht
  exact hg.2 s hS β σ ht' ⟨T,hT⟩ hsize

theorem lemma52_semantic_proved : Lemma52Semantic :=
  lemma52_semantic_of lemma52_proved

private theorem starts_native {d n : ℕ} {G : Graph n} {v z s : ℝ} (hz : 0 < z)
    (hb : prescribedStart G d s v (Real.log z)) : fine_starts G d s v z := by
  unfold prescribedStart at hb
  rw [exp_log hz] at hb
  rw [fine_starts,measure_eq,update_eq G hz]
  unfold exponent
  rw [← neg_mul,← neg_mul]
  exact hb

theorem corollary53_semantic_of (h : Corollary53) : Corollary53Semantic := by
  obtain ⟨_,_,K,hK,h⟩ := h
  refine ⟨K,hK,eventually_atTop.mp ?_⟩
  filter_upwards [native_degree_proved,h] with d hd hG
  refine ⟨hd,native_whp_of hG ?_⟩
  intro n G hg s hs v hv hu
  obtain ⟨h1,h0⟩ := hg s hs v hv hu
  constructor
  · intro b z hb hz hmin hmax
    exact lower_of G v hz (h1 b (critical_one.mp hb) (Real.log z) hmin (Real.log_le_log hz hmax))
  · intro b z hb hz hmin hmax
    exact starts_native hz (h0 b (Native51.critical_zero.mp hb) (Real.log z) hmin
      (Real.log_le_log hz hmax))

theorem corollary53_semantic_proved : Corollary53Semantic :=
  corollary53_semantic_of corollary53_proved

end
end Transition.Relaxed

#print axioms Transition.Relaxed.lemma52_semantic_proved
#print axioms Transition.Relaxed.corollary53_semantic_proved
