import Transition.SmallActivityComparison
namespace Transition.Local
open P8Hardcore Finset SimpleGraph
open scoped Sym2
noncomputable section
open Classical
set_option maxHeartbeats 650000
variable {V : Type} [Fintype V] (G : SimpleGraph V) (u : V → ℝ) (v w : V)

/-- Restrict an approximate primitive on the edge-deleted graph to the
vacant slice, then extend it along every legal edge that inserts v. -/
theorem project_puncture (hu : ∀ i, 0 < u i) {B : ℝ} (hb : 0 < B)
    (hh : Projectable (puncture G v w) u B) :
    Projectable G u ((1 + 2*u v)*B*(1+u v) + 2) := by
  intro g hg
  let H := puncture G v w
  let h := pull G v w g
  have hlegal := pull_legal G v w g
  obtain ⟨f,hf⟩ := hh _ hlegal
  let q := extend G v w g f
  let k := g - birthGradient G q
  have hk := residual_legal G hg q
  have hv : 0 < u v := hu v
  have hc : cAt G u k = cAt G u g := by
    funext X
    simp only [cAt,squareAt,k,skew_residual]
  have hbound : raw H u (eAt H u (h - birthGradient H f)) ≤ B * raw H u (cAt H u h) := by
    rw [raw_E H u hu,raw_curl H u hu hlegal,mul_left_comm B]
    exact mul_le_mul_of_nonneg_left hf (partition_pos H u (fun i => (hu i).le)).le
  have hlo : baseSum G u v (eAt G u k) ≤ B * ((1+u v)*raw G u (cAt G u g)) :=
    (base_extension G u v w hu hg f).trans (hbound.trans
      (mul_le_mul_of_nonneg_left (pull_curl G u v w hu g) hb.le))
  have he : raw G u (eAt G u k) ≤ ((1 + 2*u v)*B*(1+u v) + 2) * raw G u (cAt G u g) := by
    refine (residual_bound G u v hu hk (extend_vertex G v w hg f)).trans ?_
    rw [hc]
    exact (add_le_add (mul_le_mul_of_nonneg_left hlo (by positivity : 0 ≤ 1 + 2*u v))
      le_rfl).trans_eq (by ring)
  rw [raw_E G u hu,raw_curl G u hu hg,mul_left_comm (_ + 2) (partition G u)] at he
  exact ⟨q,le_of_mul_le_mul_left he (partition_pos G u (fun i => (hu i).le))⟩

def Scalar (γ : ℝ) : Prop := ∀ f, γ * variance (hardCore G u) f ≤ birthEnergy G u f

theorem one_cycle_project (hu : ∀ i, 0 < u i) (hu' : ∀ i, u i ≤ 1.05)
    (ha : (G.deleteEdges {s(v,w)}).IsAcyclic) {γ : ℝ} (hγ : 0 < γ)
    (hf : Scalar (puncture G v w) u γ) :
    Projectable G u ((1 + 2*1.05)/(γ/(1+1.05)) + 2) := by
  have hp := project_of_coercive (puncture G v w) u hu hγ
    (forest_coercive _ u hu ha hf)
  have hq := project_puncture G u v w hu (by positivity : 0 < 1/γ) hp
  intro g hg
  obtain ⟨f,hf⟩ := hq g hg
  refine ⟨f,hf.trans (mul_le_mul_of_nonneg_right ?_ ?_)⟩
  · have hv := hu v
    have hw := hu' v
    rw [div_div_eq_mul_div]
    refine add_le_add ?_ le_rfl
    calc
      _ ≤ (1 + 2*1.05)*(1/γ)*(1+1.05) := by gcongr
      _ = _ := by ring
  · have h := raw_curl G u hu hg
    have hpos : 0 ≤ raw G u (cAt G u g) :=
      sum_nonneg fun X _ => mul_nonneg (wpos G u hu X) (cpos G u hu g X)
    exact nonneg_of_mul_nonneg_right (hpos.trans_eq h) (partition_pos G u (fun i => (hu i).le))

/-- Section 9. A uniform scalar bound on the graph and the forest obtained
by deleting one edge implies uniform coercivity for all one-forms.
We use γ₀ = γ/(1+Λ) to pay for carrying the field to the edge-deleted graph. -/
theorem one_cycle_coercive (hu : ∀ i, 0 < u i) (hu' : ∀ i, u i ≤ 1.05)
    (ha : (G.deleteEdges {s(v,w)}).IsAcyclic) {γ : ℝ} (hγ : 0 < γ)
    (hp : Scalar G u γ) (hf : Scalar (puncture G v w) u γ)
    (g : Field G) (hg : Legal G g) :
    min γ (1/((1 + 2*1.05)/(γ/(1+1.05)) + 2)) * E G u g ≤ K G u g :=
  coercive_of_project G u hu (by positivity) hp
    (one_cycle_project G u v w hu hu' ha hγ hf) g hg

end
end Transition.Local
#print axioms Transition.Local.one_cycle_coercive
