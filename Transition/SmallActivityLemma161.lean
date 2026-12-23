import Transition.SmallActivitySemantic91
import Transition.SmallActivitySmoothBoundary
namespace Transition.Smooth
open P8Hardcore Finset Real Local Green Herbst
noncomputable section
open Classical
set_option maxHeartbeats 900000
variable {n d : ℕ} {a K C θ : ℝ} (G : Graph n) (u : Fin n → ℝ)
open Part Filter Topology
variable {B J R : Finset (Fin n)} {i : Fin n} {k : ℕ}

theorem sum_pen (r : Reg d a K C θ) (hd : DegreeLE G d)
    (hu : ∀ i, a ≤ u i ∧ u i ≤ 1.05) (hb : pseudo G B) (hr : R ⊆ B)
    (hdp : Deep G B R J k) (h : State G → ℝ) :
    (∑ i ∈ J, mean (hardCore G u) (fun X => pen G B (piR G u B X) h i)) ≤
      excess d K C θ k * D G u B h + localCost d C * D G u R h := by
  have hp (i) := r.ha.trans_le (hu i).1
  let μ := hardCore G u
  have hk := fiber_kernel G μ B (hardCore_pos G u hp)
  have he (S) : D G u S h = mean μ (step (piR G u B) (death G S h)) := by
    rw [D_eq]
    exact (mean_step hk (fiber_reversible G μ B) _).symm
  rw [he,he]
  unfold mean
  rw [sum_comm,mul_sum,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun X _ => ?_
  rw [← mul_sum,mul_left_comm (excess _ _ _ _ _),mul_left_comm (localCost _ _),← mul_add]
  exact mul_le_mul_of_nonneg_left (boundary G u r hd hu hb hr hdp h X) (hardCore_pos G u hp X).le

theorem inner_zero (hu : ∀ i, 0 < u i) (B : Finset (Fin n)) (h : State G → ℝ) :
    D G u B (root G u B h) = 0 := by
  refine sum_eq_zero fun i hi => ?_
  rw [site_birth G u hu]
  simp only [jump,mean,jump_in G u hi,zero_pow (by decide : 2 ≠ 0),mul_zero,sum_const_zero]

theorem smooth_explicit (r : Reg d a K C θ) (hd : DegreeLE G d)
    (hu : ∀ i, a ≤ u i ∧ u i ≤ 1.05) (hb : pseudo G B)
    (k : ℕ) (h : State G → ℝ) :
    birthEnergy G u (root G u B h) ≤ D G u Bᶜ h +
      (4*3^d*excess d K C θ k)*D G u B h +
      (1+4*3^d*localCost d C)*D G u (rim G B (k+2)) h := by
  have hp (i) := r.ha.trans_le (hu i).1
  let J := cut G B
  let T := rim G B (k+2)
  let R := B ∩ T
  have hj : J ⊆ Bᶜ := filter_subset _ _
  have hr : R ⊆ B := inter_subset_left
  have hh : birthEnergy G u (root G u B h) = D G u Bᶜ (root G u B h) := by
    rw [← sum_siteCost G u _ hp,← sum_add_sum_compl B]
    change D G u B _ + _ = _
    rw [inner_zero G u hp,zero_add]
    rfl
  rw [hh]
  have he : (Bᶜ.filter (· ∈ cut G B)) = J := by
    ext i
    exact mem_filter.trans ⟨And.right,fun h => ⟨hj h,h⟩⟩
  refine le_trans (sum_le_sum fun i hi => site_outer G u hd hp (fun j => (hu j).2) B h i hi) ?_
  rw [sum_add_distrib,← sum_filter,he,sum_add_distrib,← mul_sum]
  have h1 := D_mono G u hp h (cut_rim G B (k+2))
  have h2 := sum_pen G u r hd hu hb hr (deep_rim G B k) h
  have h3 := D_mono G u hp h (inter_subset_right : R ⊆ T)
  have hc : 0 ≤ localCost d C := by unfold localCost;positivity
  refine le_trans (add_le_add le_rfl (add_le_add h1 (mul_le_mul_of_nonneg_left
    (h2.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left h3 hc))) (by positivity)))) ?_
  change D G u Bᶜ h + (D G u T h + _ * (_ + _ * D G u T h)) ≤ _
  unfold T
  exact le_of_eq (by ring)

theorem small_excess (r : Reg d a K C θ) {ε : ℝ} (he : 0 < ε) :
    ∃ k : ℕ, 4*3^d*excess d K C θ k ≤ ε := by
  have ht := tendsto_pow_atTop_nhds_zero_of_lt_one r.hθ.le r.hθ'
  have hh : Tendsto (fun k => 4*3^d*excess d K C θ k) atTop (𝓝 0) := by
    simpa only [zero_pow (by decide : 2 ≠ 0),mul_zero,excess] using
      (((ht.pow 2).const_mul (32*C^2*coeff d K)).const_mul ((4:ℝ)*3^d))
  exact (hh.eventually (ge_mem_nhds he)).exists

theorem root_eq (B : Finset (Fin n)) (h : State G → ℝ) :
    root G u B h = fun X => √(condSq G (hardCore G u) h B X) := by
  funext X
  rw [root,piR,fiber_mean]
  rfl
end
end Transition.Smooth

namespace Transition
open P8Hardcore Finset Real Local Smooth
noncomputable section
open Classical

def Lemma161 : Prop :=
  ∀ d : ℕ, 3 ≤ d → ∀ a : ℝ, 0 < a → a ≤ 1 → ∀ ε : ℝ, 0 < ε →
    ∃ (L : ℕ) (C : ℝ), 0 < C ∧
      ∀ (n : ℕ) (G : Graph n) (u : Fin n → ℝ), DegreeLE G d →
        (∀ i, a ≤ u i ∧ u i ≤ 1.05) → ∀ B : Finset (Fin n), pseudo G B →
          ∀ h : State G → ℝ, birthEnergy G u (fun X => √(condSq G (hardCore G u) h B X)) ≤
            D G u Bᶜ h + ε*D G u B h + C*D G u (rim G B L) h

theorem lemma161_proved : Lemma161 := by
  intro d hd a ha ha' ε he
  obtain ⟨K,C,θ,r⟩ := exists_reg hd ha ha'
  obtain ⟨k,hk⟩ := small_excess r he
  refine ⟨k+2,1+4*3^d*localCost d C,by unfold localCost;positivity,?_⟩
  intro n G u hdeg hu B hb h
  rw [← root_eq]
  have hp (i) := ha.trans_le (hu i).1
  have hn : 0 ≤ D G u B h := sum_nonneg fun i _ => siteCost_nonneg G u h hp i
  exact (smooth_explicit G u r hdeg hu hb k h).trans
    (add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_right hk hn)) le_rfl)
end
end Transition
#print axioms Transition.lemma161_proved
namespace Transition
open P8Hardcore Finset Real Local Smooth
open scoped Sym2
noncomputable section
open Classical
set_option maxHeartbeats 950000

namespace Native161
variable {n : ℕ} (G : Graph n) (u : Fin n → ℝ) (B : Finset (Fin n))

def energy (h : State G → ℝ) :=
  ∑ i ∈ B, ∑ X, Native91.law G u X *
    (if hi : Available G X i then u i * (h (insertState G X i hi) - h X)^2 else 0)

def conditional (h : State G → ℝ) (X : State G) :=
  let F := univ.filter (fun Y : State G => Y.val \ B = X.val \ B)
  (∑ Y ∈ F, Native91.law G u Y * h Y^2) / ∑ Y ∈ F, Native91.law G u Y

def boundary (L : ℕ) :=
  univ.filter fun i => ∃ j ∉ B, ∃ x ∈ B, G.Adj j x ∧
    ((∃ p : G.Walk i j, p.length ≤ L) ∨ (∃ p : G.Walk i x, p.length ≤ L))

def per_component :=
  let H := G.comap (fun j : ↥B => j.val)
  ∀ i : ↥B,
    let T := H.comap (fun j : {j // H.Reachable i j} => j.val)
    T.IsAcyclic ∨ ∃ x y, (T.deleteEdges {s(x,y)}).IsAcyclic

theorem boundary_eq (L : ℕ) : boundary G B L = rim G B L := by
  ext i
  simp only [boundary,rim,mem_filter,mem_univ,true_and]
  constructor
  · rintro ⟨j,hj,x,hx,ha,h⟩
    have hn : x ∈ Part.N G B j := mem_filter.mpr ⟨hx,ha⟩
    exact ⟨j,mem_filter.mpr ⟨mem_compl.mpr hj,x,hn⟩,x,hn,h⟩
  rintro ⟨j,hj,x,hx,h⟩
  exact ⟨j,mem_compl.mp (mem_filter.mp hj).1,x,(mem_filter.mp hx).1,(mem_filter.mp hx).2,h⟩

theorem energy_eq (hu : ∀ i, 0 < u i) (h : State G → ℝ) :
    energy G u B h = D G u B h := by
  refine sum_congr rfl fun i _ => ?_
  rw [site_birth G u hu,jump,mean,mul_sum]
  refine sum_congr rfl fun X _ => ?_
  by_cases hx : Available G X i
  · rw [dif_pos hx,birthGradient,dif_pos hx,mul_left_comm (u i)]
    rfl
  simp [hx,birthGradient]
end Native161

def Lemma161Semantic : Prop :=
  ∀ d : ℕ, 3 ≤ d → ∀ a : ℝ, 0 < a → a ≤ 1 → ∀ ε : ℝ, 0 < ε →
    ∃ (L : ℕ) (C : ℝ), 0 < C ∧
      ∀ (n : ℕ) (G : Graph n) (u : Fin n → ℝ), (∀ i, (univ.filter (G.Adj i)).card ≤ d) →
        (∀ i, a ≤ u i ∧ u i ≤ 1.05) → ∀ B : Finset (Fin n), Native161.per_component G B →
          ∀ h : State G → ℝ, Native161.energy G u univ
            (fun X => √(Native161.conditional G u B h X)) ≤
              Native161.energy G u Bᶜ h + ε*Native161.energy G u B h +
                C*Native161.energy G u (Native161.boundary G B L) h

theorem lemma161_semantic_of (root : Lemma161) : Lemma161Semantic := by
  intro d hd a ha ha' ε he
  obtain ⟨L,C,hC,h⟩ := root d hd a ha ha' ε he
  refine ⟨L,C,hC,?_⟩
  intro n G u hdeg hu B hb f
  have hp (i) := ha.trans_le (hu i).1
  have hd' : DegreeLE G d := by
    intro i
    have hh : ((univ.filter (G.Adj i)) : Set (Fin n)) = G.neighborSet i := by ext; simp
    rw [← hh,Set.ncard_coe_Finset]
    exact hdeg i
  simp only [Native161.energy_eq G u _ hp,Native161.boundary_eq]
  have he' : D G u univ = birthEnergy G u := funext fun g => sum_siteCost G u g hp
  rw [he']
  exact h n G u hd' hu B hb f

theorem lemma161_semantic_proved : Lemma161Semantic := lemma161_semantic_of lemma161_proved
end
end Transition
#print axioms Transition.lemma161_semantic_proved