import Transition.SmallActivityBridgeDBAll
import Transition.SmallActivityBridgeSpectral
import Transition.SmallActivityBridgeH
import Transition.SmallActivityBridgeNull
import Transition.SmallActivityBridgeCuts
namespace Transition.Table
noncomputable section
open Classical P8Hardcore Finset Filter
open scoped Topology
set_option maxHeartbeats 1000000
variable {V : Type} {B : ℝ}
open Spread Local Band Empirical MeasureTheory
variable {d : ℕ} {n : ℕ → ℕ} {G : ∀ i, Graph (n i)} {v : ℕ → ℝ}
  {g : ∀ i, Field (G i)} {R : ∀ i, State (G i) → ℝ}
  {W : ℕ → Type} [∀ i, Fintype (W i)] {p : ∀ i, W i → ℝ} {π : ∀ i, W i → V → Fin (n i)}
  {N : V → Fin d → V} {o : V} {φ : ℕ → ℕ} {ν : Measure (Record V)} {l : ℝ}
variable {T : SimpleGraph V} {C M a : ℝ} {k : ℕ → Option ℕ} {y : ℕ → ℝ}
open Bridge

def ScalarTest (N : V → Fin d → V) (F : V → Record V → ℝ) :=
  (∀ j, Continuous (F j)) ∧
    ∀ {m} (G : Graph m) (g : Field G) (R : State G → ℝ) {W : Type} [Fintype W]
      (π : W → V → Fin m), (∀ a, Covers N G (π a)) → Descends G g R π F

structure LimitData (T : SimpleGraph V) (N : V → Fin d → V) (o : V)
    (ν : Measure (Record V)) (C B : ℝ) (y : ℕ → ℝ) : Prop where
  probability : IsProbabilityMeasure ν
  bounded : ∀ᵐ x ∂ν, Bounded B x
  consistent : ∀ᵐ x ∂ν, Consistent N x
  db : ∀ j, MeasureDB N j ν (y 0)
  nonsingular : ∀ P : Record V → Prop,
    (∀ᵐ x ∂ν, P x) → ∀ᵐ x ∂ν, ∀ L, P (after L x)
  lower : ∀ F, ScalarTest N F →
    -(C * ∫ x, (F o x)^2 ∂ν) ≤ ∫ x, neighborProd N o F x ∂ν
  root : y 0 * (∫ x, square o x ∂ν) = y 1
  edge : (y 0)^2 * (∫ x, adjacent N o x ∂ν) = y 2
  finite : ∀ᵐ x ∂ν, Summable fun j => remoteCost T N o (y 0) j x
  summable : Summable (fun j => ∫ x, remoteCost T N o (y 0) j x ∂ν)
  energy : (∫ x, ∑' j, remoteCost T N o (y 0) j x ∂ν) ≤ energySup y

theorem limit_data [Countable V] (hn : ∀ i, 0 < n i) (ha : 0 < a)
    (hv : ∀ i, a ≤ v i ∧ v i ≤ 1.05)
    (hd : ∀ i, DegreeLE (G i) d) (hG : ∀ᶠ i in atTop, Lower (G i) C)
    (ht : T.Connected) (hN : TreePorts T N) (hπ : ∀ i a, Covers N (G i) (π i a))
    (hu : ∀ i, Uniform (p i) (π i) o) (hp : ∀ i, IsProbability (p i))
    (hR : ∀ i, normSq (hardCore (G i) (fun _ => v i)) (R i) = 1)
    (he : Tendsto (fun i => birthEnergy (G i) (fun _ => v i) (R i)/(n i:ℝ)) atTop (𝓝 0))
    (hbad : ∀ r, Tendsto (fun i => badRootFraction (G i) r) atTop (𝓝 0))
    (hM : 0 ≤ M) (hg : ∀ i, Legal (G i) (g i))
    (hf : ∀ i, Diffuse (G i) (fun _ => v i) (g i) (R i) M)
    (hy : Convergent n G v R g k id y) (hk : ∀ r, y (r+4) ≤ y 3) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ ν, DrawLimit G v g R p π φ ν ∧
      LimitData T N o ν C (Real.sqrt (M/a)) y := by
  obtain ⟨φ,hφ,ν,hν,hb,h⟩ := draw_subseq ha (fun i => (hv i).1) hM hf hR hp π
  letI := hν
  have hφ' := hφ.tendsto_atTop
  have hw (i) := ha.trans_le (hv i).1
  have hl : Tendsto (v ∘ φ) atTop (𝓝 (y 0)) := (hy 0).comp hφ'
  have hl' : 0 < y 0 := ha.trans_le (ge_of_tendsto hl (Eventually.of_forall fun i => (hv _).1))
  have hc := h.consistent hφ' ht hN hπ hu hp hw hR hbad hg
  have hdb (j) := (h.db_all hφ' hl hπ hu hd hN ht hp
    (fun i => ⟨hw i,(hv i).2⟩) hR he j).measure hl'.le
  have hr := h.root hl hπ hu hf hw hn
  have hb' (i) (s : State (G i) × W i) :=
    record_bound (G i) ha (hv i).1 _ _ hM (hf i) (π i s.2) s.1
  have hsup : BddAbove (Set.range (fun r => y (r+4))) :=
    ⟨y 3,by rintro _ ⟨r,rfl⟩; exact hk r⟩
  have hs := br_H hb (h.partial_energy hφ' hl hN hπ hu hp hw hR hb' hbad ht
    (D:=energySup y) (fun r => ⟨_,le_csSup hsup (Set.mem_range_self r),(hy (r+4)).comp hφ'⟩))
  refine ⟨φ,hφ,ν,h,hν,hb,hc,hdb,fun _ ht' => finite_toggles hdb hl' hc ht',?_,
    tendsto_nhds_unique hr.1 ((hy 1).comp hφ'),tendsto_nhds_unique hr.2 ((hy 2).comp hφ'),
    hs.1,hs.2.1,hs.2.2⟩
  exact fun F hF => h.lower hφ' hG hπ hu hw hF.1
    (Eventually.of_forall fun i => hF.2 (G i) (g i) (R i) (π i) (hπ i))
end
end Transition.Table
#print axioms Transition.Table.limit_data