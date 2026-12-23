import Transition.SmallActivityGreenCompat
import Transition.SmallActivityGreenBlockSum
import Transition.SmallActivityGreenMove
namespace Transition.Green
open P8Hardcore Finset Real Local
noncomputable section
open Classical
set_option maxHeartbeats 850000
variable {V : Type} [Fintype V] (G : SimpleGraph V) (u σ : V → ℝ)
open scoped Compat
variable {G} {B C : Finset V}

theorem block_insert (X : State (blockGraph G B)) (i : ↥B)
    (hi : Available _ X i) :
    (blockStateEquiv G B (insertState _ X i hi)).val.val =
      insert i.val (blockStateEquiv G B X).val.val := by
  change (insert i X.val).map (Function.Embedding.subtype (· ∈ B)) = _
  exact map_insert _ _ _

theorem glue_insert (s : Split G B C) (X : State (blockGraph G B)) (Y : State (blockGraph G C))
    (i : ↥B) (hi : Available _ X i) :
    ∃ hv : Available G (glue s X Y) i.val,
      glue s (insertState _ X i hi) Y = insertState G (glue s X Y) i.val hv := by
  have he : (glue s (insertState _ X i hi) Y).val = insert i.val (glue s X Y).val := by
    rw [glue_val,glue_val,block_insert]
    exact insert_union _ _ _
  have hh : i.val ∉ (glue s X Y).val := by
    rw [glue_val]
    intro hx
    rcases mem_union.mp hx with h|h
    · obtain ⟨j,hj,heq⟩ := mem_map.mp h
      exact hi.1 ((show j = i from Subtype.ext heq) ▸ hj)
    exact disjoint_left.mp s.disjoint i.property ((blockStateEquiv G C Y).property h)
  exact ⟨⟨hh,by rw [← he];exact (glue s (insertState _ X i hi) Y).property⟩,Subtype.ext he⟩

theorem block_control (s : Split G B C) (Y : State (blockGraph G C))
    {a : V → ℝ} {f : State G → ℝ} (hf : control G a f) :
    control (blockGraph G B) (fun i => a i.val) (fun X => f (glue s X Y)) := by
  intro i X
  by_cases hi : Available (blockGraph G B) X i
  · obtain ⟨hv,he⟩ := glue_insert s X Y i hi
    have h := hf i.val (glue s X Y)
    rw [birthGradient,dif_pos hv] at h
    simp only [birthGradient,dif_pos hi,he]
    exact h
  simp only [birthGradient,dif_neg hi,abs_zero]
  exact (abs_nonneg _).trans (hf _ (emptyState G))

omit [Fintype V] in
theorem avg_control {S : Type} [Fintype S] (μ : S → ℝ) (hμ : IsProbability μ)
    {a : V → ℝ} (f : S → State G → ℝ) (hf : ∀ i, control G a (f i)) :
    control G a (fun X => mean μ (fun x => f x X)) := by
  intro i X
  have he : birthGradient G (fun Y => mean μ (fun x => f x Y)) i X =
      mean μ (fun x => birthGradient G (f x) i X) := by
    by_cases hi : Available G X i <;> simp [birthGradient,hi,mean,mul_sub,sum_sub_distrib]
  rw [he,mean]
  refine (abs_sum_le_sum_abs _ _).trans (le_trans (b:=∑ x, μ x * a i)
    (sum_le_sum fun x _ => ?_) (by rw [← sum_mul,hμ.2,one_mul]))
  rw [abs_mul,abs_of_nonneg (hμ.1 _)]
  exact mul_le_mul_of_nonneg_left (hf x i X) (hμ.1 _)

def avgC (s : Split G B C) (f : State G → ℝ) (X : State (blockGraph G B)) :=
  mean (hardCore (blockGraph G C) (u ∘ Subtype.val)) (fun Y => f (glue s X Y))

theorem product_cov (s : Split G B C) (f g : State G → ℝ) :
    cov G u f g =
      cov (blockGraph G B) (u ∘ Subtype.val) (avgC u s f) (avgC u s g) +
      mean (hardCore (blockGraph G B) (u ∘ Subtype.val))
        (fun X => cov (blockGraph G C) (u ∘ Subtype.val)
          (fun Y => f (glue s X Y)) (fun Y => g (glue s X Y))) := by
  unfold cov
  rw [split_mean_product s u,split_mean_product s u f,split_mean_product s u g]
  simp only [avgC,mean,mul_sub,sum_sub_distrib]
  ring

theorem sum_bound (s : Split G B C) (hu : ∀ i, 0 < u i)
    {m : ↥B → ↥B → ℝ} {r : ↥C → ↥C → ℝ}
    (hm : BoundBy (blockGraph G B) (u ∘ Subtype.val) m)
    (hr : BoundBy (blockGraph G C) (u ∘ Subtype.val) r) :
    BoundBy G u (blockSum B C m r) := by
  intro a b f g hf hg
  have hB := hc_prob (blockGraph G B) (u ∘ Subtype.val) (fun i => (hu _).le)
  have hC := hc_prob (blockGraph G C) (u ∘ Subtype.val) (fun i => (hu _).le)
  rw [product_cov u s,bil_sum]
  refine (abs_add_le _ _).trans (add_le_add (hm _ _ _ _ ?_ ?_) ?_)
  · exact avg_control _ hC (fun Y X => f (glue s X Y)) (fun Y => block_control s Y hf)
  · exact avg_control _ hC (fun Y X => g (glue s X Y)) (fun Y => block_control s Y hg)
  unfold mean
  let K := bil r (fun i => a i.val) (fun i => b i.val)
  refine (abs_sum_le_sum_abs _ _).trans (le_trans (b:=∑ X,
    hardCore (blockGraph G B) (u ∘ Subtype.val) X * K)
    (sum_le_sum fun X _ => ?_) (by rw [← sum_mul,hB.2,one_mul]))
  rw [abs_mul,abs_of_nonneg (hB.1 X)]
  apply mul_le_mul_of_nonneg_left _ (hB.1 X)
  dsimp only
  simp_rw [glue_swap s X]
  exact hr _ _ _ _ (block_control s.swap X hf) (block_control s.swap X hg)
end
end Transition.Green
#print axioms Transition.Green.sum_bound