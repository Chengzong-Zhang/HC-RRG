import Transition.RayleighCompact
import Mathlib.Topology.Order.Compact

namespace Transition
noncomputable section
open Classical P8Hardcore
variable {V : Type} [Fintype V] [Nonempty V] (G : SimpleGraph V)

def rayleigh (z : ℝ) (f : State G → ℝ) : ℝ :=
  dirichlet (hardCore G (fun _ => z)) (heatBath G z) f /
    variance (hardCore G (fun _ => z)) f

theorem rayleigh_attained {z : ℝ} (hz : 0 < z) :
    ∃ f ∈ rayleighSphere G, 0 < variance (hardCore G (fun _ => z)) f ∧
      spectralGap (hardCore G (fun _ => z)) (heatBath G z) = rayleigh G z f ∧
      0 < rayleigh G z f := by
  let μ := hardCore G (fun _ => z)
  let P := heatBath G z
  have hnon : (rayleighSphere G).Nonempty := by
    obtain ⟨v⟩ := ‹Nonempty V›
    let S : State G := ⟨{v}, by simp [SimpleGraph.isIndepSet_iff]⟩
    have hbit := variance_pos_of_ne (hardCore_pos G _ (fun _ => hz)) (bit G v)
      (x:=S) (y:=emptyState G) (by simp [bit,S,emptyState])
    obtain ⟨f,hf,_⟩ := rayleigh_normalization G hz (bit G v) hbit
    exact ⟨f,hf⟩
  have hD : Continuous (fun f => dirichlet μ P f) := by
    simp only [μ,P,dirichlet_heatBath G z hz]
    exact (continuous_birth_fixed G _).div_const _
  have hC : ContinuousOn (rayleigh G z) (rayleighSphere G) :=
    hD.continuousOn.div (continuous_variance_fixed μ).continuousOn
      (fun _ hf => (rayleigh_variance_pos G hz hf).ne')
  obtain ⟨f,hf,hmin⟩ := (rayleigh_compact G).exists_isMinOn hnon hC
  have hpos := rayleigh_variance_pos G hz hf
  have hle (g : State G → ℝ) (hg : 0 < variance μ g) : rayleigh G z f ≤ rayleigh G z g := by
    obtain ⟨g',hg',he⟩ := rayleigh_normalization G hz g hg
    exact (hmin hg').trans_eq (he z hz)
  have hbest : spectralGap μ P = rayleigh G z f := by
    unfold spectralGap
    apply le_antisymm
    · exact csInf_le ⟨rayleigh G z f,fun q hq => by
        obtain ⟨g,hg,rfl⟩ := hq
        exact hle g hg⟩ ⟨f,hpos,rfl⟩
    · exact le_csInf ⟨_, f,hpos,rfl⟩ (fun q hq => by
        obtain ⟨g,hg,rfl⟩ := hq
        exact hle g hg)
  have hb : 0 < birthEnergy G (fun _ => z) f := by
    apply lt_of_le_of_ne (birthEnergy_nonneg G _ (fun _ => hz) f)
    intro he
    have hf' := birthEnergy_eq_zero_constant G _ (fun _ => hz) f he.symm
    have hv : variance μ f = 0 := by
      rw [hf']
      have hm (a : ℝ) : mean μ (fun _ => a) = a := by
        simp only [mean,← Finset.sum_mul,hardCore_sum G _ (fun _ => hz.le),one_mul,μ]
      have hconst (a : ℝ) : variance μ (fun _ => a) = 0 := by
        have h := hm a
        change (∑ x, μ x*a) = a at h
        simp only [variance,mean,h,sub_self,zero_pow (by decide : (2:ℕ) ≠ 0),
          mul_zero,Finset.sum_const_zero]
      exact hconst _
    exact hpos.ne' hv
  refine ⟨f,hf,hpos,hbest,?_⟩
  unfold rayleigh
  rw [dirichlet_heatBath G z hz]
  exact div_pos (div_pos hb (mul_pos
    (Nat.cast_pos.mpr Fintype.card_pos) (by linarith))) hpos

theorem gap_positive_general {z : ℝ} (hz : 0 < z) :
    0 < spectralGap (hardCore G (fun _ => z)) (heatBath G z) := by
  obtain ⟨f,_,_,he,hf⟩ := rayleigh_attained G hz
  exact he ▸ hf

end
end Transition
