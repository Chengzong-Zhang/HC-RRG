import Transition.GeometryVacancyFieldTailSizeWhp
import Transition.GeometryVacancyFieldWeighted
import Transition.GeometryVacancyFieldTailJensen

namespace Transition.Band
noncomputable section
open Classical Filter Finset MeasureTheory P8Hardcore Real
open scoped Topology

variable {V : Type} {d n : ℕ} {N : V → Fin d → V} {v : V}
  {G : Graph n} {s : Fin n → Bool}
  {m : ℕ → ℕ} {F : ∀ k, Graph (m k)} {σ : ∀ k, Fin (m k) → Bool}
  {c : ∀ k, RandomCover N v (F k) (σ k)}
  {ν : Measure (V → Bool)} [IsProbabilityMeasure ν]

/-- A single diagonal works for every bounded convergent sequence of
observables of the chosen finite spin supports. -/
theorem CoverLimit.local_mean_diagonal (h : CoverLimit N v c ν id) (S : ℕ → Finset V) :
    ∃ φ : ℕ → ℕ, Tendsto φ atTop atTop ∧
      ∀ (g : ∀ r, (↑(S r) → Bool) → ℝ) (f : (V → Bool) → ℝ) (B : ℝ),
        0 ≤ B → (∀ r a, |g r a| ≤ B) →
        (∀ᵐ ω ∂ν, Tendsto (fun r => g r (readSpin (S r) ω)) atTop (𝓝 (f ω))) →
        Tendsto (fun r => P8Hardcore.mean ((c (φ r)).freq (S r)) (g r))
          atTop (𝓝 (∫ ω, f ω ∂ν)) := by
  obtain ⟨φ,hφ,hdiag⟩ := diagonal_frequency (fun r => h.converges (S r))
  refine ⟨φ,hφ,?_⟩
  intro g f B hB hg hf
  have hm (r : ℕ) : Measurable (fun ω : V → Bool => g r (readSpin (S r) ω)) := by
    have he : Measurable (readSpin (S r)) :=
      measurable_pi_lambda _ fun i => measurable_pi_apply i.val
    exact (measurable_of_countable (g r)).comp he
  have hd : Tendsto (fun r => ∫ ω, g r (readSpin (S r) ω) ∂ν)
       atTop (𝓝 (∫ ω, f ω ∂ν)) :=
    tendsto_integral_of_dominated_convergence (fun _ => B)
      (fun r => (hm r).aestronglyMeasurable) (integrable_const _)
      (fun r => Eventually.of_forall fun ω => by rw [Real.norm_eq_abs]; exact hg _ _) hf
  have hab := (hdiag g B hB hg).add hd
  rw [zero_add] at hab
  apply hab.congr
  intro r
  rw [← finite_integral ν (readSpin (S r)) (h.measurable (S r)) (g r)]
  simp only [id_eq,sub_add_cancel]

private theorem RandomCover.local_mean (a : RandomCover N v G s) (S : Finset V)
    (g : (↑S → Bool) → ℝ) (b : Fin n → ℝ)
    (he : ∀ proj : V → Fin n, Covers N G proj →
      g (readSpin S (s ∘ proj)) = b (proj v)) :
    P8Hardcore.mean (a.freq S) g = rateAvg b := by
  letI := a.space
  letI := a.prob
  have hb : rateAvg b = ∫ w, b (a.proj w v) ∂a.law := by
    rw [← finite_integral a.law (fun w => a.proj w v) a.measurable b]
    simp only [P8Hardcore.mean,a.uniform,rateAvg,← mul_sum,one_div,div_eq_mul_inv,
      mul_comm,mul_one,← sum_mul]
  unfold RandomCover.freq
  rw [hb,finite_integral a.law _ (a.cylinder _)]
  apply integral_congr_ae
  filter_upwards [a.cover] with w hw
  exact he _ hw

private def supportAdjacentStars (N : V → Fin d → V) (v : V) (r : ℕ) : Finset V :=
  supportStar N v r ∪ univ.biUnion (fun j => supportStar N (N v j) r)

/- The functions used below are invariant under a permutation of the
neighbor coordinates. This is needed to evaluate them on the finite graph
without choosing a port numbering that depends on the lift. -/
def NeighborSymmetric (f : Star d → ℝ) : Prop :=
  ∀ (x : Star d) (e : Equiv.Perm (Fin d)), f (x.1, x.2 ∘ e) = f x

private noncomputable def numberedNeighbors (G : Graph n)
    (hr : ∀ i, (G.neighborSet i).ncard = d) (i : Fin n) :
    Fin d ≃ {j // G.Adj i j} :=
  (Fintype.equivFinOfCardEq (by
    classical
    have h := Field.row_size hr i
    rw [Fintype.card_subtype]
    exact h)).symm

def graphStar (G : Graph n) (hr : ∀ i, (G.neighborSet i).ncard = d)
    (p : Fin n → ℝ) (i : Fin n) : Star d :=
  (p i, fun j => p (numberedNeighbors G hr i j))

theorem graphStar_prod (G : Graph n) (hr : ∀ i, (G.neighborSet i).ncard = d)
    (p : Fin n → ℝ) (i : Fin n) (f : ℝ → ℝ) :
    (∏ j, f ((graphStar G hr p i).2 j)) = ∏ j ∈ Field.neighbors G i, f (p j) := by
  exact (Equiv.prod_comp (numberedNeighbors G hr i) (fun j => f (p j.val))).trans
    (Finset.prod_subtype (p:=G.Adj i) (Field.neighbors G i)
      (fun _ => by simp [Field.neighbors]) (fun j => f (p j))).symm

theorem graphStar_sum (G : Graph n) (hr : ∀ i, (G.neighborSet i).ncard = d)
    (p : Fin n → ℝ) (i : Fin n) (f : ℝ → ℝ) :
    (∑ j, f ((graphStar G hr p i).2 j)) = ∑ j ∈ Field.neighbors G i, f (p j) := by
  exact (Equiv.sum_comp (numberedNeighbors G hr i) (fun j => f (p j.val))).trans
    (Finset.sum_subtype (p:=G.Adj i) (Field.neighbors G i)
      (fun _ => by simp [Field.neighbors]) (fun j => f (p j))).symm

private theorem Covers.symmetric_star {proj : V → Fin n} (h : Covers N G proj)
    (hr : ∀ i, (G.neighborSet i).ncard = d)
    (rev : ∀ v j, ∃ k, N (N v j) k = v)
    (l : ℝ) (r : ℕ) (f : Star d → ℝ) (hf : NeighborSymmetric f) (w : V) :
    f (msgStar N w (s ∘ proj) l r) = f (graphStar G hr (fieldMsg G s l r) (proj w)) := by
  let e₀ : Fin d ≃ {j // G.Adj (proj w) j} :=
    Equiv.ofBijective (fun j => ⟨proj (N w j),h.adj w j⟩)
      ⟨fun i j he => h.simple w (congrArg Subtype.val he),
        fun i => by obtain ⟨j,hj⟩ := h.onto w i i.2; exact ⟨j,Subtype.ext hj⟩⟩
  let e := e₀.trans (numberedNeighbors G hr (proj w)).symm
  rw [← hf (graphStar G hr (fieldMsg G s l r) (proj w)) e]
  apply congrArg f
  apply Prod.ext
  · exact h.root rev s l r w
  · funext j
    change rootMsg N (s ∘ proj) l r (N w j) =
      fieldMsg G s l r ((numberedNeighbors G hr (proj w)) (e j))
    rw [h.root rev]
    simp [e,e₀]

private theorem adjacentStars_fill (r : ℕ) (l : ℝ) (ω : V → Bool) :
    let S := supportAdjacentStars N v r
    let ω' := fillSpin S (readSpin S ω)
    msgStar N v ω' l r = msgStar N v ω l r ∧
      ∀ j, msgStar N (N v j) ω' l r = msgStar N (N v j) ω l r := by
  dsimp only
  refine ⟨star_local (fun i hi => ?_),fun j => star_local (fun i hi => ?_)⟩
  · have hs : i ∈ supportAdjacentStars N v r := mem_union_left _ hi
    simp [fillSpin,readSpin,hs]
  · have hs : i ∈ supportAdjacentStars N v r :=
      mem_union_right _ (mem_biUnion.mpr ⟨j,mem_univ _,hi⟩)
    simp [fillSpin,readSpin,hs]

/-- All symmetric bounded tests of one star share an empirical
diagonal, including products of tests at distinct thresholds. -/
theorem CoverLimit.tail_symmetric_star_diagonal (h : CoverLimit N v c ν id)
    (rev : ∀ w j, ∃ k, N (N w j) k = w)
    (hreg : ∀ k i, ((F k).neighborSet i).ncard = d)
    {l : ℝ} (hl : 0 ≤ l) (R : ℕ → ℕ) (x : (V → Bool) → Star d) :
    ∃ φ : ℕ → ℕ, Tendsto φ atTop atTop ∧
      ∀ (f : Star d → ℝ) (K : ℝ), NeighborSymmetric f → 0 ≤ K →
      (∀ z, (0 ≤ z.1 ∧ z.1 ≤ 1) → (∀ j, 0 ≤ z.2 j ∧ z.2 j ≤ 1) → |f z| ≤ K) →
      (∀ᵐ ω ∂ν, Tendsto (fun k => f (msgStar N v ω l (R k))) atTop (𝓝 (f (x ω)))) →
      Tendsto (fun k => rateAvg (f ∘ graphStar (F (φ k)) (hreg (φ k))
        (fieldMsg (F (φ k)) (σ (φ k)) l (R k)))) atTop (𝓝 (∫ ω, f (x ω) ∂ν)) := by
  let S := fun k => supportStar N v (R k)
  obtain ⟨φ,hφ,hmean⟩ := h.local_mean_diagonal S
  refine ⟨φ,hφ,?_⟩
  intro f K hf hK hfbox hlim
  let g (k : ℕ) : (↑(S k) → Bool) → ℝ := f ∘ starFrom N v l (R k)
  have hb (k) (z : ↑(S k) → Bool) : |g k z| ≤ K := by
    change |f (msgStar N v (fillSpin (S k) z) l (R k))| ≤ K
    have ha := star_unit hl N v (fillSpin (S k) z) (R k)
    exact hfbox _ ha.1 ha.2
  have hlim' : ∀ᵐ ω ∂ν, Tendsto (fun k => g k (readSpin (S k) ω)) atTop (𝓝 (f (x ω))) :=
    hlim.mono fun ω hw => hw.congr fun k => by simp [g,S,star_read]
  apply (hmean g (fun ω => f (x ω)) K hK hb hlim').congr
  intro k
  apply RandomCover.local_mean
  intro proj hproj
  simpa [g,S,star_read] using hproj.symmetric_star (hreg (φ k)) rev l (R k) f hf v

/-- Common limits of the first moments, second moments, and adjacent product of two
symmetric tests on complete stars. -/
theorem CoverLimit.tail_bilinear_diagonal (h : CoverLimit N v c ν id)
    (rev : ∀ w j, ∃ k, N (N w j) k = w)
    (hreg : ∀ k i, ((F k).neighborSet i).ncard = d)
    {l M K : ℝ} (hM : 0 ≤ M) (hK : 0 ≤ K)
    (R : ℕ → ℕ) (x : V → (V → Bool) → Star d)
    (f g : Star d → ℝ) (hf : NeighborSymmetric f) (hg : NeighborSymmetric g)
    (hfb : ∀ z, 0 ≤ f z ∧ f z ≤ M) (hgb : ∀ z, 0 ≤ g z ∧ g z ≤ K)
    (hlim : ∀ᵐ ω ∂ν,
      Tendsto (fun r => f (msgStar N v ω l (R r))) atTop (𝓝 (f (x v ω))) ∧
      Tendsto (fun r => g (msgStar N v ω l (R r))) atTop (𝓝 (g (x v ω))) ∧
      ∀ j, Tendsto (fun r => g (msgStar N (N v j) ω l (R r))) atTop (𝓝 (g (x (N v j) ω)))) :
    ∃ (φ : ℕ → ℕ) (u w : ∀ k, Fin (m (φ k)) → ℝ),
      Tendsto φ atTop atTop ∧ (∀ k i, 0 ≤ u k i ∧ u k i ≤ M) ∧
        (∀ k i, 0 ≤ w k i ∧ w k i ≤ K) ∧
        Tendsto (fun k => rateAvg (u k)) atTop (𝓝 (∫ ω, f (x v ω) ∂ν)) ∧
        Tendsto (fun k => rateAvg (w k)) atTop (𝓝 (∫ ω, g (x v ω) ∂ν)) ∧
        Tendsto (fun k => rateAvg (fun i => u k i^2)) atTop (𝓝 (∫ ω, f (x v ω)^2 ∂ν)) ∧
        Tendsto (fun k => rateAvg (fun i => w k i^2)) atTop (𝓝 (∫ ω, g (x v ω)^2 ∂ν)) ∧
        Tendsto (fun k => rateAvg (fun i => u k i * rateAdj (F (φ k)) (w k) i)) atTop
          (𝓝 (∫ ω, f (x v ω) * ∑ j, g (x (N v j) ω) ∂ν)) := by
  let S := fun r => supportAdjacentStars N v (R r)
  obtain ⟨φ,hφ,hdiag⟩ := h.local_mean_diagonal S
  let p := fun r => fieldMsg (F (φ r)) (σ (φ r)) l (R r)
  let Z := fun r => graphStar (F (φ r)) (hreg (φ r)) (p r)
  let u := fun r i => f (Z r i)
  let w := fun r i => g (Z r i)
  have hsingle (f₀ : Star d → ℝ) (hsym : NeighborSymmetric f₀)
      {B : ℝ} (hB : 0 ≤ B) (hb : ∀ z, 0 ≤ f₀ z ∧ f₀ z ≤ B)
      (ht : ∀ᵐ ω ∂ν, Tendsto (fun r => f₀ (msgStar N v ω l (R r)))
        atTop (𝓝 (f₀ (x v ω)))) :
      Tendsto (fun r => rateAvg (f₀ ∘ Z r)) atTop (𝓝 (∫ ω, f₀ (x v ω) ∂ν)) := by
    let a (r : ℕ) (z : ↑(S r) → Bool) := f₀ (msgStar N v (fillSpin _ z) l (R r))
    have ha := hdiag a (fun ω => f₀ (x v ω)) B hB
      (fun r z => by rw [abs_of_nonneg (hb _).1]; exact (hb _).2)
      (ht.mono fun ω hω => hω.congr fun r =>
        (congrArg f₀ (adjacentStars_fill (N:=N) (v:=v) (R r) l ω).1).symm)
    apply ha.congr
    intro r
    apply RandomCover.local_mean
    intro proj hp
    exact (congrArg f₀ (adjacentStars_fill (N:=N) (v:=v) (R r) l
      (σ (φ r) ∘ proj)).1).trans (hp.symmetric_star (hreg (φ r)) rev l (R r) f₀ hsym v)
  have hu := hsingle f hf hM hfb (hlim.mono fun _ hw => hw.1)
  have hw := hsingle g hg hK hgb (hlim.mono fun _ hw => hw.2.1)
  let test (r : ℕ) (z : ↑(S r) → Bool) :=
    f (msgStar N v (fillSpin _ z) l (R r)) *
      ∑ j, g (msgStar N (N v j) (fillSpin _ z) l (R r))
  have hpair := hdiag test (fun ω => f (x v ω) * ∑ j, g (x (N v j) ω))
    (M*((d:ℝ)*K)) (by positivity) (fun r z => by
      dsimp [test]
      rw [abs_of_nonneg (mul_nonneg (hfb _).1 (sum_nonneg fun j _ => (hgb _).1))]
      apply mul_le_mul (hfb _).2 _ (sum_nonneg fun j _ => (hgb _).1) hM
      calc
        _ ≤ ∑ _j : Fin d, K :=
          sum_le_sum (fun j _ => (hgb (msgStar N (N v j) (fillSpin _ z) l (R r))).2)
        _ = _ := by simp) ?_
  swap
  · filter_upwards [hlim] with ω hω
    apply (hω.1.mul (tendsto_finset_sum univ fun j _ => hω.2.2 j)).congr
    intro r
    obtain ⟨ha,hb⟩ := adjacentStars_fill (N:=N) (v:=v) (R r) l ω
    dsimp only [test,S]
    rw [ha]
    simp only [hb]
  have hpair' : Tendsto
      (fun r => rateAvg (fun i => u r i * rateAdj (F (φ r)) (w r) i))
      atTop (𝓝 (∫ ω, f (x v ω) * ∑ j, g (x (N v j) ω) ∂ν)) := by
    apply hpair.congr
    intro r
    apply RandomCover.local_mean
    intro proj hp
    obtain ⟨ha,hb⟩ := adjacentStars_fill (N:=N) (v:=v) (R r) l (σ (φ r) ∘ proj)
    dsimp only [test,S]
    simp only [ha,hb,hp.symmetric_star (hreg (φ r)) rev l (R r) f hf,
      hp.symmetric_star (hreg (φ r)) rev l (R r) g hg]
    exact congrArg (fun q => u r (proj v) * q) (hp.sum v (w r))
  have hsquare (f₀ : Star d → ℝ) (hsym : NeighborSymmetric f₀) {B : ℝ}
      (hb : ∀ z, 0 ≤ f₀ z ∧ f₀ z ≤ B)
      (ht : ∀ᵐ ω ∂ν, Tendsto (fun r => f₀ (msgStar N v ω l (R r))) atTop (𝓝 (f₀ (x v ω)))) :
      Tendsto (fun r => rateAvg (fun i => f₀ (Z r i)^2)) atTop (𝓝 (∫ ω, f₀ (x v ω)^2 ∂ν)) :=
    hsingle (fun z => f₀ z^2) (fun z e => by simp only [hsym z e]) (sq_nonneg B)
      (fun z => ⟨sq_nonneg _, pow_le_pow_left₀ (hb z).1 (hb z).2 _⟩)
      (ht.mono fun _ hz => hz.pow 2)
  exact ⟨φ,u,w,hφ,fun _ _ => hfb _,fun _ _ => hgb _,hu,hw,
    hsquare f hf hfb (hlim.mono fun _ hw => hw.1),
    hsquare g hg hgb (hlim.mono fun _ hw => hw.2.1),hpair'⟩

/-- Weighted cut estimates pass to tail observables that use an entire
star at each endpoint. Both stars are read from the same finite cylinder. -/
theorem CoverLimit.tail_symmetric_weighted_cut (h : CoverLimit N v c ν id)
    (rev : ∀ w j, ∃ k, N (N w j) k = w) (hd : 0 < d)
    (hpos : ∀ᶠ k in atTop, 0 < m k)
    (hreg : ∀ k i, ((F k).neighborSet i).ncard = d)
    {l t K : ℝ} (hK : 0 ≤ K) (hcut : ∀ᶠ k in atTop, CriticalCut 1000 t d (F k))
    (R : ℕ → ℕ) (x : V → (V → Bool) → Star d)
    (f g : Star d → ℝ) (hf : NeighborSymmetric f) (hg : NeighborSymmetric g)
    (hfb : ∀ z, 0 ≤ f z ∧ f z ≤ K) (hgb : ∀ z, 0 ≤ g z ∧ g z ≤ K)
    (hlim : ∀ᵐ ω ∂ν,
      Tendsto (fun r => f (msgStar N v ω l (R r))) atTop (𝓝 (f (x v ω))) ∧
      Tendsto (fun r => g (msgStar N v ω l (R r))) atTop (𝓝 (g (x v ω))) ∧
      ∀ j, Tendsto (fun r => g (msgStar N (N v j) ω l (R r))) atTop (𝓝 (g (x (N v j) ω)))) :
    let X := (d:ℝ) * ∫ ω, f (x v ω) ∂ν
    let Y := (d:ℝ) * ∫ ω, g (x v ω) ∂ν
    |(d:ℝ) * (∫ ω, f (x v ω) * ∑ j, g (x (N v j) ω) ∂ν) - X*Y| ≤
      t*X*Y+1000*L d*t⁻¹*K*(X+Y) := by
  intro X Y
  obtain ⟨φ,u,w,hφ,hfu,hgw,hu,hw,_,_,hpair'⟩ :=
    h.tail_bilinear_diagonal rev hreg hK hK R x f g hf hg hfb hgb hlim
  have hevent : ∀ᶠ r in atTop,
      |(d:ℝ)*rateAvg (fun i => u r i * rateAdj (F (φ r)) (w r) i) -
        ((d:ℝ)*rateAvg (u r))*((d:ℝ)*rateAvg (w r))| ≤
      t*((d:ℝ)*rateAvg (u r))*((d:ℝ)*rateAvg (w r))+
        1000*L d*t⁻¹*K*((d:ℝ)*rateAvg (u r)+(d:ℝ)*rateAvg (w r)) := by
    filter_upwards [hφ.eventually hpos,hφ.eventually hcut] with r hn hc
    have he : Field.row (F (φ r)) (w r) = rateAdj (F (φ r)) (w r) := by
      funext i
      simp only [rateAdj,adjacencyEntry,ite_mul,one_mul,zero_mul,← sum_filter,Field.row,Field.neighbors]
    have hs := Field.scaled_cut hd hn hc hK (u r) (w r) (hfu r) (hgw r)
    rw [he] at hs
    have hm (b : Fin (m (φ r)) → ℝ) : Vacancy.mass d b = (d:ℝ)*rateAvg b := by
      unfold Vacancy.mass rateAvg
      ring
    simpa only [hm] using hs
  have hX : Tendsto (fun r => (d:ℝ)*rateAvg (u r)) atTop (𝓝 X) := hu.const_mul _
  have hY : Tendsto (fun r => (d:ℝ)*rateAvg (w r)) atTop (𝓝 Y) := hw.const_mul _
  exact le_of_tendsto_of_tendsto (((hpair'.const_mul _).sub (hX.mul hY)).abs)
    (((hX.const_mul t).mul hY).add ((hX.add hY).const_mul (1000*L d*t⁻¹*K))) hevent

private theorem prob_integrable (q : (V → Bool) → ℝ) (w : V)
    (hq : TailPosterior N ν w q) (hb : ∀ᵐ ω ∂ν, 0 ≤ q ω ∧ q ω ≤ 1) :
    Integrable q ν := by
  refine (integrable_const (μ:=ν) (1:ℝ)).mono'
    ((hq.1 0).mono (outside_sub _) le_rfl).aestronglyMeasurable ?_
  exact hb.mono fun _ h => by rw [Real.norm_eq_abs,abs_of_nonneg h.1]; exact h.2

/-- A common subsequence on any finite collection of sites, identified
with the chosen versions of the actual occupation posteriors. -/
theorem GibbsBalls.tail_common_sites {a : Forward N} {l : ℝ} {hl : 0 ≤ l}
    (h : GibbsBalls a ν l hl) (S : Finset V)
    (p : V → (V → Bool) → ℝ) (hp : ∀ w, TailPosterior N ν w (p w))
    (hb : ∀ w, ∀ᵐ ω ∂ν, 0 ≤ p w ω ∧ p w ω ≤ 1) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ᵐ ω ∂ν, ∀ w ∈ S,
      Tendsto (fun k => rootMsg N ω l (2*φ k+2) w) atTop (𝓝 (p w ω)) := by
  have hmeasure (w : V) : TendstoInMeasure ν (fun k ω => rootMsg N ω l (2*k+2) w)
      atTop (p w) := by
    obtain ⟨x,_,hx⟩ := (h.balls w).shell.converges
    obtain ⟨y,ψ,hy,hψ,hlim⟩ := (h.balls w).shell.subsequence
    obtain ⟨hq,he⟩ := h.tail w hψ (hlim.mono fun _ hw => hw.1)
    have heven : Tendsto (fun k : ℕ => 2*k) atTop atTop :=
      tendsto_atTop_mono (fun k => show k ≤ 2*k by omega) tendsto_id
    have hx' : TendstoInMeasure ν (fun k ω => rootMsg N ω l (2*k+2) w)
        atTop (fun ω => (x ω).1) := by
      have heq : ((fun k ω => coord ((h.balls w).field k ω) none) ∘ (fun k : ℕ => 2*k)) =
          (fun k ω => rootMsg N ω l (2*k+2) w) := by
        funext k ω
        exact congrArg Prod.fst (h.field w k ω)
      rw [← heq]
      exact (hx none).comp heven
    have hmeas (k : ℕ) : AEStronglyMeasurable
        (fun ω => rootMsg N ω l (2*ψ k+2) w) ν := by
      have hh := ((h.balls w).shell.adapted none (2*ψ k)).mono
        ((h.balls w).shell.sub _ _) le_rfl
      simpa only [coord,h.field] using hh.aestronglyMeasurable
    have hy' : TendstoInMeasure ν (fun k ω => rootMsg N ω l (2*ψ k+2) w)
        atTop (fun ω => (y ω).1) := by
      apply tendstoInMeasure_of_tendsto_ae hmeas
      exact hlim.mono fun ω hw => by simpa only [h.field] using hw.1.fst_nhds
    have hyb : ∀ᵐ ω ∂ν, 0 ≤ (y ω).1 ∧ (y ω).1 ≤ 1 := by
      filter_upwards [hlim] with ω hw
      exact ⟨ge_of_tendsto hw.1.fst_nhds (Eventually.of_forall fun k =>
        ((h.balls w).shell.bounded (2*ψ k) ω none).1),
        le_of_tendsto hw.1.fst_nhds (Eventually.of_forall fun k =>
          ((h.balls w).shell.bounded (2*ψ k) ω none).2)⟩
    have hqb : ∀ᵐ ω ∂ν, 0 ≤ tailField N w l ψ ω ∧ tailField N w l ψ ω ≤ 1 := by
      filter_upwards [he,hyb] with ω hω h₀
      simpa only [hω] using h₀
    have hxp := (tendstoInMeasure_ae_unique (hx'.comp hψ.tendsto_atTop) hy').trans
      (he.symm.trans (hq.ae_eq (hp w) (prob_integrable _ _ hq hqb) (prob_integrable _ _ (hp w) (hb w))))
    exact hx'.congr (fun _ => EventuallyEq.rfl) hxp
  obtain ⟨φ,hφ,he⟩ := common_subsequence (fun w : ↑S => hmeasure w.val)
  exact ⟨φ,hφ,he.mono fun _ hw w hmem => hw ⟨w,hmem⟩⟩

theorem GibbsBalls.tail_posterior_weighted_cut {a : Forward N} {l : ℝ} {hl : 0 ≤ l}
    (h : GibbsBalls a ν l hl) (hc : CoverLimit N v c ν id) (hd : 0 < d)
    (hpos : ∀ᶠ k in atTop, 0 < m k)
    (hreg : ∀ k i, ((F k).neighborSet i).ncard = d)
    {t K : ℝ} (hK : 0 ≤ K) (hcut : ∀ᶠ k in atTop, CriticalCut 1000 t d (F k))
    (p : V → (V → Bool) → ℝ) (hp : ∀ w, TailPosterior N ν w (p w))
    (hb : ∀ w, ∀ᵐ ω ∂ν, 0 ≤ p w ω ∧ p w ω ≤ 1)
    (f g : Star d → ℝ) (hf : NeighborSymmetric f) (hg : NeighborSymmetric g)
    (hfb : ∀ z, 0 ≤ f z ∧ f z ≤ K) (hgb : ∀ z, 0 ≤ g z ∧ g z ≤ K)
    (hcont : ∀ᵐ ω ∂ν,
      ContinuousAt f (p v ω,fun j => p (N v j) ω) ∧
      ContinuousAt g (p v ω,fun j => p (N v j) ω) ∧
      ∀ i, ContinuousAt g (p (N v i) ω,fun j => p (N (N v i) j) ω)) :
    let x w ω : Star d := (p w ω,fun j => p (N w j) ω)
    let X := (d:ℝ) * ∫ ω, f (x v ω) ∂ν
    let Y := (d:ℝ) * ∫ ω, g (x v ω) ∂ν
    |(d:ℝ) * (∫ ω, f (x v ω) * ∑ j, g (x (N v j) ω) ∂ν) - X*Y| ≤
      t*X*Y+1000*L d*t⁻¹*K*(X+Y) := by
  let S := radius N 2 v
  obtain ⟨φ,_,hφ⟩ := h.tail_common_sites S p hp hb
  apply hc.tail_symmetric_weighted_cut (l:=l) a.rev hd hpos hreg hK hcut (fun k => 2*φ k+2)
    _ f g hf hg hfb hgb
  filter_upwards [hφ,hcont] with ω hω ht
  have hv : v ∈ S := by simp [S,radius]
  have hn (i : Fin d) : N v i ∈ S := in_radius N 1 v i (by simp [radius])
  have hnn (i j : Fin d) : N (N v i) j ∈ S :=
    in_radius N 1 v i (in_radius N 0 (N v i) j (by simp [radius]))
  have hroot : Tendsto (fun r => msgStar N v ω l (2*φ r+2)) atTop
      (𝓝 (p v ω,fun j => p (N v j) ω)) :=
    (hω v hv).prodMk_nhds (tendsto_pi_nhds.mpr fun j => hω _ (hn j))
  exact ⟨ht.1.tendsto.comp hroot,ht.2.1.tendsto.comp hroot,fun j =>
    (ht.2.2 j).tendsto.comp ((hω _ (hn j)).prodMk_nhds
      (tendsto_pi_nhds.mpr fun i => hω _ (hnn j i)))⟩

/-- The two scales in the exterior cut test cancel exactly, with the
same constant as the finite graph estimate. -/
theorem tail_weighted_budget {β X Y Q : ℝ} (r : Vacancy.Ready d β)
    (hx : 0 ≤ X) (hy : 0 ≤ Y) (hx' : X ≤ 2*L d) (hy' : Y ≤ 2*L d)
    (hcut : |Q-X*Y| ≤ Vacancy.tiny d β*X*Y +
      1000*L d*(Vacancy.tiny d β)⁻¹*power d (-β)*(X+Y)) :
    |Q-X*Y| ≤ 4004*Vacancy.tiny d β*L d^2 := by
  have he : power d (-β) = Vacancy.tiny d β*Vacancy.tiny d β := by
    unfold Vacancy.tiny power
    rw [← rpow_add r.hp]
    congr 1
    ring
  rw [he,mul_assoc (1000*L d) _ (Vacancy.tiny d β*Vacancy.tiny d β),
    inv_mul_cancel_left₀ r.ht.ne'] at hcut
  have hl : 0 < L d := by linarith [r.hL]
  have h₁ := mul_le_mul_of_nonneg_left (mul_le_mul hx' hy' hy (by positivity)) r.ht.le
  have h₂ := mul_le_mul_of_nonneg_left (add_le_add hx' hy') (mul_pos r.ht hl).le
  refine hcut.trans ?_
  linarith only [h₁,h₂]

/-- Clamping finite approximants supplies the coordinate bound even at
vertices whose weights have not yet reached the limiting range. -/
theorem GibbsBalls.tail_weighted_error {a : Forward N} {l : ℝ} {hl : 0 ≤ l} {β : ℝ}
    (h : GibbsBalls a ν l hl) (hc : CoverLimit N v c ν id) (r : Vacancy.Ready d β)
    (hpos : ∀ᶠ k in atTop, 0 < m k)
    (hreg : ∀ k i, ((F k).neighborSet i).ncard = d)
    (hcut : ∀ᶠ k in atTop, CriticalCut 1000 (Vacancy.tiny d β) d (F k))
    (p : V → (V → Bool) → ℝ) (hp : ∀ w, TailPosterior N ν w (p w))
    (hb : ∀ w, ∀ᵐ ω ∂ν, 0 ≤ p w ω ∧ p w ω ≤ 1)
    (f g : Star d → ℝ) (hf : NeighborSymmetric f) (hg : NeighborSymmetric g)
    (hcont : ∀ᵐ ω ∂ν,
      ContinuousAt f (p v ω,fun j => p (N v j) ω) ∧
      ContinuousAt g (p v ω,fun j => p (N v j) ω) ∧
      ∀ i, ContinuousAt g (p (N v i) ω,fun j => p (N (N v i) j) ω))
    (hbounds : ∀ᵐ ω ∂ν,
      (0 ≤ f (p v ω,fun j => p (N v j) ω) ∧
        f (p v ω,fun j => p (N v j) ω) ≤ power d (-β)) ∧
      (0 ≤ g (p v ω,fun j => p (N v j) ω) ∧
        g (p v ω,fun j => p (N v j) ω) ≤ power d (-β)) ∧
      ∀ i, 0 ≤ g (p (N v i) ω,fun j => p (N (N v i) j) ω) ∧
        g (p (N v i) ω,fun j => p (N (N v i) j) ω) ≤ power d (-β))
    (hX : (d:ℝ)*(∫ ω, f (p v ω,fun j => p (N v j) ω) ∂ν) ≤ 2*L d)
    (hY : (d:ℝ)*(∫ ω, g (p v ω,fun j => p (N v j) ω) ∂ν) ≤ 2*L d) :
    let x w ω : Star d := (p w ω,fun j => p (N w j) ω)
    |(d:ℝ)*(∫ ω, f (x v ω)*(∑ j, g (x (N v j) ω)) ∂ν) -
      ((d:ℝ)*(∫ ω, f (x v ω) ∂ν))*((d:ℝ)*(∫ ω, g (x v ω) ∂ν))| ≤
        4004*Vacancy.tiny d β*L d^2 := by
  intro x
  let K := power d (-β)
  have hK : 0 ≤ K := by unfold K power; positivity
  let clip (z : ℝ) := min K (max 0 z)
  have hclip : Continuous clip := continuous_const.min (continuous_const.max continuous_id)
  have hfix {z : ℝ} (hz : 0 ≤ z ∧ z ≤ K) : clip z = z := by
    simp [clip,max_eq_right hz.1,min_eq_right hz.2]
  have hbox (z : ℝ) : 0 ≤ clip z ∧ clip z ≤ K :=
    ⟨le_min hK (le_max_left _ _),min_le_left _ _⟩
  have he := h.tail_posterior_weighted_cut hc r.hd hpos hreg hK hcut p hp hb
    (clip ∘ f) (clip ∘ g)
    (fun z e => congrArg clip (hf z e)) (fun z e => congrArg clip (hg z e))
    (fun z => hbox _) (fun z => hbox _)
    (hcont.mono fun _ ht => ⟨hclip.continuousAt.comp ht.1,
      hclip.continuousAt.comp ht.2.1,fun j => hclip.continuousAt.comp (ht.2.2 j)⟩)
  dsimp only [Function.comp_apply] at he
  have hf' : (fun ω => clip (f (x v ω))) =ᵐ[ν] fun ω => f (x v ω) :=
    hbounds.mono fun _ h => hfix h.1
  have hg' : (fun ω => clip (g (x v ω))) =ᵐ[ν] fun ω => g (x v ω) :=
    hbounds.mono fun _ h => hfix h.2.1
  have hfg : (fun ω => clip (f (x v ω))*(∑ j, clip (g (x (N v j) ω)))) =ᵐ[ν]
      fun ω => f (x v ω)*(∑ j, g (x (N v j) ω)) := by
    filter_upwards [hbounds] with ω hω
    rw [hfix hω.1]
    congr 1
    exact sum_congr rfl fun j _ => hfix (hω.2.2 j)
  change |(d:ℝ)*(∫ ω, clip (f (x v ω))*(∑ j, clip (g (x (N v j) ω))) ∂ν) -
      ((d:ℝ)*(∫ ω, clip (f (x v ω)) ∂ν))*((d:ℝ)*(∫ ω, clip (g (x v ω)) ∂ν))| ≤ _ at he
  rw [integral_congr_ae hfg,integral_congr_ae hf',integral_congr_ae hg'] at he
  exact tail_weighted_budget r
    (mul_nonneg r.hp.le (integral_nonneg_of_ae (hbounds.mono fun _ h => h.1.1)))
    (mul_nonneg r.hp.le (integral_nonneg_of_ae (hbounds.mono fun _ h => h.2.1.1)))
    hX hY he

def exteriorStar {d : ℕ} (τ cap : ℝ) (z : Star d) : ℝ :=
  if τ < z.1 then 0 else min cap (∏ j : Fin d, (1-upper τ (z.2 j)))

def exteriorTest {d : ℕ} (τ cap R₀ : ℝ) (b : Option ℝ) (z : Star d) : ℝ :=
  match b with
  | none => lower τ z.1
  | some b => b * (exteriorStar τ cap z / R₀)

theorem exteriorTest_symmetric {d : ℕ} (τ cap R₀ : ℝ) (b : Option ℝ) :
    NeighborSymmetric (exteriorTest (d:=d) τ cap R₀ b) := by
  intro z e
  cases b with
  | none => rfl
  | some b =>
    simp only [exteriorTest,exteriorStar,Function.comp_apply]
    rw [Equiv.prod_comp e (fun j => 1-upper τ (z.2 j))]

private theorem cut_continuousAt (τ x : ℝ) (hx : x ≠ τ) :
    ContinuousAt (upper τ) x ∧ ContinuousAt (lower τ) x := by
  rcases lt_or_gt_of_ne hx with h|h
  · refine ⟨(show ContinuousAt (fun _ : ℝ => (0:ℝ)) x from continuousAt_const).congr ?_,
      continuousAt_id.congr ?_⟩
    · filter_upwards [gt_mem_nhds h] with y hy
      simp [upper,not_lt_of_ge hy.le]
    · filter_upwards [gt_mem_nhds h] with y hy
      simp [lower,not_lt_of_ge hy.le]
  · refine ⟨continuousAt_id.congr ?_,
      (show ContinuousAt (fun _ : ℝ => (0:ℝ)) x from continuousAt_const).congr ?_⟩
    · filter_upwards [lt_mem_nhds h] with y hy
      simp [upper,hy]
    · filter_upwards [lt_mem_nhds h] with y hy
      simp [lower,hy]

theorem exteriorTest_continuousAt {d : ℕ} {τ cap R₀ : ℝ} (b : Option ℝ)
    {z : Star d} (hz : z.1 ≠ τ) (hj : ∀ j, z.2 j ≠ τ) :
    ContinuousAt (exteriorTest τ cap R₀ b) z := by
  cases b with
  | none => exact (cut_continuousAt τ _ hz).2.comp continuousAt_fst
  | some b =>
    apply (show ContinuousAt (fun _ : Star d => b) z from continuousAt_const).mul
    apply ContinuousAt.div_const
    change ContinuousAt (exteriorStar τ cap) z
    rcases lt_or_gt_of_ne hz with h|h
    · have hp : ContinuousAt (fun y : Star d => ∏ j : Fin d, (1-upper τ (y.2 j))) z := by
        refine tendsto_finset_prod Finset.univ fun j _ => ?_
        have hjc : ContinuousAt (fun y : Star d => y.2 j) z :=
          ((continuous_apply j).comp continuous_snd).continuousAt
        have hupper : ContinuousAt (fun y : Star d => upper τ (y.2 j)) z :=
          (cut_continuousAt τ (z.2 j) (hj j)).1.comp_of_eq hjc rfl
        exact continuousAt_const.sub hupper
      have hmin : ContinuousAt
          (fun y : Star d => min cap (∏ j : Fin d, (1-upper τ (y.2 j)))) z :=
        (show ContinuousAt (fun _ : Star d => cap) z from continuousAt_const).min hp
      refine hmin.congr ?_
      filter_upwards [continuousAt_fst.preimage_mem_nhds (gt_mem_nhds h)] with y hy
      exact (if_neg (not_lt_of_ge (show y.1 < τ from hy).le)).symm
    · apply (show ContinuousAt (fun _ : Star d => (0:ℝ)) z from continuousAt_const).congr
      filter_upwards [continuousAt_fst.preimage_mem_nhds (lt_mem_nhds h)] with y hy
      exact (if_pos (show τ < y.1 from hy)).symm

private theorem exteriorTest_range {d : ℕ} {τ cap R₀ D : ℝ}
    (b : Option ℝ) (hR₀ : 0 < R₀) (hcap : 0 ≤ cap) (hτ : τ ≤ D)
    (hD : 0 ≤ D) (hnorm : ∀ a ∈ b, 0 ≤ a ∧ a*cap ≤ D*R₀)
    (z : Star d) (hroot : 0 ≤ z.1) (hrow : ∀ j, 0 ≤ z.2 j ∧ z.2 j ≤ 1) :
    0 ≤ exteriorTest τ cap R₀ b z ∧ exteriorTest τ cap R₀ b z ≤ D := by
  cases b with
  | none =>
    by_cases ht : τ < z.1
    · simpa only [exteriorTest,lower,if_pos ht] using And.intro (le_rfl : (0:ℝ) ≤ 0) hD
    · simpa only [exteriorTest,lower,if_neg ht] using And.intro hroot ((not_lt.mp ht).trans hτ)
  | some b =>
    obtain ⟨hb,hn⟩ := hnorm b (by simp)
    have he : 0 ≤ exteriorStar τ cap z ∧ exteriorStar τ cap z ≤ cap := by
      unfold exteriorStar
      split
      · exact ⟨le_rfl,hcap⟩
      · refine ⟨le_min hcap (prod_nonneg fun j _ => sub_nonneg.mpr ?_),min_le_left _ _⟩
        unfold upper
        split
        · exact (hrow j).2
        · norm_num
    refine ⟨mul_nonneg hb (div_nonneg he.1 hR₀.le),?_⟩
    rw [exteriorTest,← mul_div_assoc,div_le_iff₀ hR₀]
    exact (mul_le_mul_of_nonneg_left he.2 hb).trans hn

/-- The three exterior tests (m,r'/R₀,Mr'/R₀) share the same actual
posterior field and the same clipping and normalization constants. -/
theorem GibbsBalls.tail_exterior_weighted_tests {a : Forward N} {l : ℝ} {hl : 0 ≤ l}
    {β τ cap : ℝ} (h : GibbsBalls a ν l hl) (hc : CoverLimit N v c ν id)
    (r : Vacancy.Ready d β) (hpos : ∀ᶠ k in atTop, 0 < m k)
    (hreg : ∀ k i, ((F k).neighborSet i).ncard = d)
    (hcut : ∀ᶠ k in atTop, CriticalCut 1000 (Vacancy.tiny d β) d (F k))
    (p : V → (V → Bool) → ℝ) (hp : ∀ w, TailPosterior N ν w (p w))
    (hb : ∀ w, ∀ᵐ ω ∂ν, 0 ≤ p w ω ∧ p w ω ≤ 1)
    (hnon : ∀ w ∈ radius N 2 v, ∀ᵐ ω ∂ν, p w ω ≠ τ)
    (hτ : τ ≤ power d (-β)) (hcap : 0 ≤ cap) :
    let R₀ := (d:ℝ)*(∫ ω, lowExteriorWeight N v p τ cap ω ∂ν)
    let low := fun w ω => lower τ (p w ω)
    let M := (d:ℝ)*(∫ ω, low v ω ∂ν)
    0 < R₀ → 0 ≤ M → M ≤ 2*L d → 2*L d*cap ≤ power d (-β)*R₀ →
    ∀ b ∈ ({none,some 1,some M} : Finset (Option ℝ)),
      let x := match b with
        | none => low v
        | some k => fun ω => k * (lowExteriorWeight N v p τ cap ω / R₀)
      |(d:ℝ)*(∫ ω, x ω*(∑ j, low (N v j) ω) ∂ν)-((d:ℝ)*∫ ω, x ω ∂ν)*M| ≤
        4004*Vacancy.tiny d β*L d^2 := by
  intro R₀ low M hR₀ hM hMmax hnorm b hb'
  let x := fun w ω => (p w ω,fun j => p (N w j) ω)
  let f := exteriorTest (d:=d) τ cap R₀ b
  let g := exteriorTest (d:=d) τ cap R₀ none
  have hbval (k : ℝ) (hk : k ∈ b) : 0 ≤ k ∧ k ≤ 2*L d := by
    cases b with
    | none => simp at hk
    | some z =>
      have he : z = 1 ∨ z = M := by simpa using hb'
      have hzk : z = k := by simpa using hk
      rw [← hzk]
      rcases he with rfl|rfl
      · exact ⟨zero_le_one,by linarith [r.hL]⟩
      · exact ⟨hM,hMmax⟩
  have hD : 0 ≤ power d (-β) := by unfold power; positivity
  have hnb (k : ℝ) (hk : k ∈ b) : 0 ≤ k ∧ k*cap ≤ power d (-β)*R₀ :=
    ⟨(hbval k hk).1,(mul_le_mul_of_nonneg_right (hbval k hk).2 hcap).trans hnorm⟩
  have hnone (k : ℝ) (hk : k ∈ (none : Option ℝ)) :
      0 ≤ k ∧ k*cap ≤ power d (-β)*R₀ := by simp at hk
  have hv : v ∈ radius N 2 v := by simp [radius]
  have hn (i : Fin d) : N v i ∈ radius N 2 v := in_radius N 1 v i (by simp [radius])
  have hnn (i j : Fin d) : N (N v i) j ∈ radius N 2 v :=
    in_radius N 1 v i (in_radius N 0 (N v i) j (by simp [radius]))
  have hcont : ∀ᵐ ω ∂ν, ContinuousAt f (x v ω) ∧
      ContinuousAt g (x v ω) ∧ ∀ j, ContinuousAt g (x (N v j) ω) := by
    filter_upwards [hnon _ hv,ae_all_iff.mpr (fun j => hnon _ (hn j)),
      ae_all_iff.mpr (fun i => ae_all_iff.mpr fun j => hnon _ (hnn i j))] with ω h₀ h₁ h₂
    exact ⟨exteriorTest_continuousAt b h₀ h₁,exteriorTest_continuousAt none h₀ h₁,
      fun j => exteriorTest_continuousAt none (h₁ j) (h₂ j)⟩
  have hbox : ∀ᵐ ω ∂ν, (0 ≤ f (x v ω) ∧ f (x v ω) ≤ power d (-β)) ∧
      (0 ≤ g (x v ω) ∧ g (x v ω) ≤ power d (-β)) ∧
      ∀ j, 0 ≤ g (x (N v j) ω) ∧ g (x (N v j) ω) ≤ power d (-β) := by
    filter_upwards [hb v,ae_all_iff.mpr (fun j => hb (N v j)),
      ae_all_iff.mpr (fun i => ae_all_iff.mpr fun j => hb (N (N v i) j))] with ω h₀ h₁ h₂
    exact ⟨exteriorTest_range b hR₀ hcap hτ hD hnb _ h₀.1 h₁,
      exteriorTest_range none hR₀ hcap hτ hD hnone _ h₀.1 h₁,
      fun j => exteriorTest_range none hR₀ hcap hτ hD hnone _ (h₁ j).1 (h₂ j)⟩
  let test : (V → Bool) → ℝ := b.elim (low v)
    (fun k ω => k*(lowExteriorWeight N v p τ cap ω/R₀))
  have hf' (ω : V → Bool) : f (x v ω) = test ω := by cases b <;> rfl
  have hg' (w : V) (ω : V → Bool) : g (x w ω) = low w ω := rfl
  have hX : (d:ℝ)*(∫ ω, f (x v ω) ∂ν) ≤ 2*L d := by
    simp_rw [hf']
    cases b with
    | none => exact hMmax
    | some k =>
      change (d:ℝ)*(∫ ω, k*(lowExteriorWeight N v p τ cap ω/R₀) ∂ν) ≤ _
      rw [integral_const_mul,integral_div]
      have h := hbval k (by simp)
      have he : (d:ℝ) * (k*((∫ ω, lowExteriorWeight N v p τ cap ω ∂ν)/R₀)) = k := by
        rw [← mul_div_assoc,← mul_div_assoc, mul_left_comm]
        change k*R₀/R₀ = k
        exact mul_div_cancel_right₀ _ hR₀.ne'
      exact he.le.trans h.2
  have he := h.tail_weighted_error hc r hpos hreg hcut p hp hb f g
    (exteriorTest_symmetric τ cap R₀ b) (exteriorTest_symmetric τ cap R₀ none)
    hcont hbox hX hMmax
  change |(d:ℝ)*(∫ ω, f (x v ω)*(∑ j, g (x (N v j) ω)) ∂ν) -
    ((d:ℝ)*(∫ ω, f (x v ω) ∂ν))*((d:ℝ)*(∫ ω, g (x v ω) ∂ν))| ≤ _ at he
  simp only [hf',hg'] at he
  have htest_def : (match (motive := Option ℝ → (V → Bool) → ℝ) b with
    | none => low v
    | some k => fun ω => k*(lowExteriorWeight N v p τ cap ω/R₀)) = test := by cases b <;> rfl
  dsimp only
  rw [htest_def]
  exact he

end
end Transition.Band

#print axioms Transition.Band.CoverLimit.local_mean_diagonal
#print axioms Transition.Band.CoverLimit.tail_bilinear_diagonal
#print axioms Transition.Band.CoverLimit.tail_symmetric_weighted_cut
#print axioms Transition.Band.GibbsBalls.tail_common_sites
#print axioms Transition.Band.GibbsBalls.tail_posterior_weighted_cut
#print axioms Transition.Band.tail_weighted_budget
#print axioms Transition.Band.GibbsBalls.tail_weighted_error
#print axioms Transition.Band.GibbsBalls.tail_exterior_weighted_tests
