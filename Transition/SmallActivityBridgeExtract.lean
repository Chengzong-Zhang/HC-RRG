import Transition.SmallActivityBridgeLower
namespace Transition.Bridge
open P8Hardcore Finset Real Local Filter Topology
noncomputable section
open Classical
set_option maxHeartbeats 1200000
variable {d : ℕ} {n : ℕ → ℕ} {G : ∀ i, Graph (n i)} {v : ℕ → ℝ}
  {g : ∀ i, Field (G i)} {R : ∀ i, State (G i) → ℝ} {T : ℕ → Option ℕ}
open Spread

def energySup (y : ℕ → ℝ) := sSup (Set.range (fun k => y (k+4)))

structure Obstruction (n : ℕ → ℕ) (G : ∀ i, Graph (n i)) (v : ℕ → ℝ)
    (R : ∀ i, State (G i) → ℝ) (T : ℕ → Option ℕ)
    (g : ∀ i, Field (G i)) (M : ℝ) (φ : ℕ → ℕ) (y : ℕ → ℝ) : Prop where
  positive : 0 ≤ M
  normal : Normal n G v R g M
  mono : StrictMono φ
  convergent : Convergent n G v R g T φ y
  energy : 0 < y 1 ∧ y 1 ≤ 1
  partial_le : ∀ k, 0 ≤ y (k+4) ∧ y (k+4) ≤ y 3
  limit : energySup y ≤ y 3
  fails : (1+y 0)*y 1 + y 2 + y 3 < y 1/4

theorem bad_energy {m : ℕ} (H : Graph m) (w : ℝ) (h : Field H) (S : Option ℕ)
    (hd : DegreeLE H d) (hw : 0 < w) (hw' : w ≤ 1.05) {ε : ℝ}
    (hb : Angle.trunc H (fun _ => w) h S < E H (fun _ => w) h/4 - ε) :
    ε ≤ 1.05*d*E H (fun _ => w) h := by
  have hu (_ : Fin m) := hw
  have he := Amp.E_nonnegative H _ h hu
  have h1 := Amp.lower_bound H _ h hd hu (fun _ => hw')
  cases S with
  | none =>
    rw [Angle.trunc] at hb
    linarith only [hb,h1,he,H_nonneg H _ h hu]
  | some k =>
    rw [Angle.trunc] at hb
    linarith only [hb,h1,he,Trunc.Ht_nn H _ h k hu]

theorem extract_bad (hd : 3 ≤ d) {a : ℝ} (ha : 0 < a)
    (hn : Tendsto n atTop atTop) (hv : ∀ᶠ i in atTop, DegreeLE (G i) d ∧ a ≤ v i ∧ v i ≤ 1.05)
    (ht : IncreasingCut T) (hr : Envelope n G v R) (h : ¬ DiffuseLower n G v R T) :
    ∃ g M φ y, Obstruction n G v R T g M φ y := by
  let u := RandomMark.uniform n v
  unfold DiffuseLower at h
  dsimp only at h
  obtain ⟨M,h⟩ := not_forall.mp h
  obtain ⟨hM,h⟩ := Classical.not_imp.mp h
  obtain ⟨g,h⟩ := not_forall.mp h
  obtain ⟨hg,h⟩ := Classical.not_imp.mp h
  obtain ⟨ε,h⟩ := not_forall.mp h
  obtain ⟨he,h⟩ := Classical.not_imp.mp h
  have hb : ∃ᶠ i in atTop, Angle.trunc (G i) (u i) (g i) (T i) < E (G i) (u i) (g i)/4 - ε :=
    by simpa only [Filter.Frequently,not_lt] using h
  obtain ⟨ψ,hψ,hbad⟩ := extraction_of_frequently_atTop hb
  have hψ' := hψ.tendsto_atTop
  have hg' : Normal (n ∘ ψ) (fun i => G (ψ i)) (v ∘ ψ)
      (fun i => R (ψ i)) (fun i => g (ψ i)) M := hψ'.eventually hg
  have ht' : IncreasingCut (T ∘ ψ) := fun k => hψ'.eventually (ht k)
  have hr' : Envelope (n ∘ ψ) (fun i => G (ψ i)) (v ∘ ψ) (fun i => R (ψ i)) :=
    ⟨hψ'.eventually hr.1,hr.2.comp hψ'⟩
  have hv' : ∀ᶠ i in atTop, DegreeLE (G (ψ i)) d ∧ a ≤ (v ∘ ψ) i ∧ (v ∘ ψ) i ≤ 1.05 :=
    hψ'.eventually hv
  have hbound := bounded hd ha (hn.comp hψ') hv' ht' hr' hM hg'
    (Eventually.of_forall fun i => (hbad i).le.trans (sub_le_self _ he.le))
  obtain ⟨χ,hχ,y,hχ'⟩ := joint _ (by positivity : 0 ≤ 8+4*(d:ℝ)) hbound
  let φ := ψ ∘ χ
  have hφ : StrictMono φ := hψ.comp hχ
  have hφ' := hφ.tendsto_atTop
  have hy : Convergent n G v R g T φ y := hχ'
  have hp := second_le ha hn hv ht hr hM hg hφ' hy
  have ht1 : Tendsto (fun i => E (G (φ i)) (u (φ i)) (g (φ i))) atTop (𝓝 (y 1)) := hy 1
  have hn1 : ε ≤ 1.05*d*y 1 := by
    refine ge_of_tendsto (ht1.const_mul (1.05*(d:ℝ))) ?_
    filter_upwards [hφ'.eventually hv] with i hi
    exact bad_energy (G (φ i)) (v (φ i)) (g (φ i)) (T (φ i)) hi.1
      (ha.trans_le hi.2.1) hi.2.2 (hbad (χ i))
  have he1 : 0 < y 1 := pos_of_mul_pos_right (he.trans_le hn1) (by positivity)
  have he2 : y 1 ≤ 1 := le_of_tendsto ht1
    (hφ'.eventually (hg.mono fun _ hi => hi.2.1))
  refine ⟨g,M,φ,y,hM,hg,hφ,hy,⟨he1,he2⟩,hp,csSup_le (Set.range_nonempty _)
    (by rintro x ⟨k,rfl⟩;exact (hp k).2),?_⟩
  have hl := ((((hy 0).const_add 1).mul ht1).add (hy 2)).add (hy 3)
  refine lt_of_le_of_lt (le_of_tendsto_of_tendsto hl ((ht1.div_const 4).sub_const ε) ?_)
    (sub_lt_self _ he)
  filter_upwards [hφ'.eventually hv,hφ'.eventually hg,
    (hn.comp hφ').eventually (eventually_gt_atTop 0)] with i hi hg' hn'
  exact (trunc_decomp (G (φ i)) (v (φ i)) (g (φ i)) (R (φ i)) (T (φ i))
    (ha.trans_le hi.2.1) hg'.2.2 hn').symm.le.trans (hbad (χ i)).le
end
end Transition.Bridge
#print axioms Transition.Bridge.extract_bad