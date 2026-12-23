import Transition.EscapePoint

namespace Transition.EscapeMarks
noncomputable section
open Real Finset Classical Vacancy
variable {n d : ℕ} (G : P8Hardcore.Graph n) (S B : Finset (Fin n))

def classSet (i : ℕ) := S.filter fun u => (B.filter (fun v => G.Adj u v)).card = i

def counts (v : Fin n) (i : ℕ) : ℝ := ((classSet G S B i).filter (fun u => G.Adj v u)).card

def profile (d : ℕ) (θ : ℝ) (i : ℕ) : ℝ :=
  (if i=0 then 1-θ else 1) * ((classSet G S B i).card/N n d)

def weight (D : Test d) (i : ℕ) : ℝ :=
  match D with
  | none => 0
  | some none => 1/((i:ℝ)+1)
  | some (some k) => if i=k.val then 1 else 0

def raw (D : Test d) (x : ℕ → ℝ) :=
  (∑ i ∈ range (K d), weight D i * x i) - cut D

def flag (i : ℕ) (c : Pigment d) := c.map Fin.val = some i

theorem coeff_expand (D : Test d) (c : Pigment d) :
    coeff D c = ∑ i ∈ range (K d), if flag i c then weight D i else 0 := by
  rcases c with _ | j
  · simp [flag,coeff]
  simp only [flag,Option.map_some,Option.some.inj,sum_ite_eq,mem_range,coeff]
  rcases D with _ | (_ | k) <;> simp [weight,Fin.ext_iff]

theorem star_expand (D : Test d) (θ : ℝ) (c : Pigment d) :
    loss θ c * coeff D c = ∑ i ∈ range (K d),
      if flag i c then weight D i * (if i=0 then 1-θ else 1) else 0 := by
  rw [coeff_expand,mul_sum]
  apply sum_congr rfl
  intro i _
  split_ifs with hf h h
  · rcases c with _ | j
    · simp [flag] at hf
    · simp [flag,h] at hf
      simp [loss,hf,mul_comm]
  · rcases c with _ | j
    · simp [flag] at hf
    · have hj : j ≠ 0 := by rintro rfl; simp [flag,Ne.symm h] at hf
      simp [loss,hj]
  all_goals simp

variable (p : SimpleFunctionPairing n d)

theorem class_pairing (i : ℕ) :
    classSet (graphOfPairing p).val S B i =
      S.filter fun u => flag i (pigment B p.val u) := by
  ext u
  simp [classSet,flag,pigment,hits_graph]

theorem class_zero :
    classSet (graphOfPairing p).val S B 0 = remaining S B p.val := by
  rw [class_pairing]
  ext u
  simp [remaining,flag,pigment,hitsB,filter_eq_empty_iff]

theorem star_pairing (D : Test d) (θ : ℝ) :
    stars S (pigment B p.val) D θ = raw D (profile (graphOfPairing p).val S B d θ) := by
  unfold stars raw
  simp_rw [star_expand]
  rw [sum_comm,sum_div]
  apply congrArg (fun x => x-cut D)
  apply sum_congr rfl
  intro i _
  unfold profile
  rw [class_pairing,← sum_filter,sum_const,nsmul_eq_mul]
  ring

theorem slots_pairing (v : Fin n) (i : ℕ) :
    ((univ.filter fun j => flag i
      (partnerPalette S (pigment B p.val) none p.val v j)).card:ℝ) =
      counts (graphOfPairing p).val S B v i := by
  unfold counts
  rw [← hits_graph,class_pairing]
  unfold hitsB
  apply congrArg (fun A : Finset (Fin d) => (A.card:ℝ))
  apply filter_congr
  intro j _
  unfold partnerPalette
  split <;> simp_all [flag]

theorem mark_pairing (v : Fin n) (D : Test d) :
    markSum (coeff D) (partnerPalette S (pigment B p.val) none p.val v) - cut D =
      raw D (counts (graphOfPairing p).val S B v) := by
  unfold markSum raw
  simp_rw [coeff_expand]
  rw [sum_comm]
  apply congrArg (fun x => x-cut D)
  apply sum_congr rfl
  intro i _
  rw [← slots_pairing,← sum_filter,sum_const,nsmul_eq_mul,mul_comm]

theorem loss_pairing (v : Fin n) (θ : ℝ) :
    vacancy (loss θ) (partnerPalette S (pigment B p.val) none p.val v) =
      (1-θ)^((classSet (graphOfPairing p).val S B 0).filter
        (fun u => (graphOfPairing p).val.Adj v u)).card := by
  have h (c : Pigment d) : loss θ c = if flag 0 c then 1-θ else 1 := by
    rcases c with _ | i <;> simp [loss,flag]
  have hc := slots_pairing S B p v 0
  unfold counts at hc
  unfold vacancy
  simp_rw [h]
  rw [← prod_filter,prod_const,Nat.cast_inj.mp hc]

def graphBirth (D : Test d) (θ : ℝ) :=
  ∑ v ∈ candidates G S true B,
    (1-θ)^((classSet G S B 0).filter (fun u => G.Adj v u)).card *
      max (raw D (counts G S B v)) 0

theorem birth_pairing (D : Test d) (θ : ℝ) :
    birth S B p.val D θ = graphBirth (graphOfPairing p).val S B D θ := by
  unfold birth graphBirth
  rw [candidateVertices_graph]
  exact sum_congr rfl fun v _ => by unfold score; rw [loss_pairing,mark_pairing]

end
end Transition.EscapeMarks
#print axioms Transition.EscapeMarks.birth_pairing
#print axioms Transition.EscapeMarks.star_pairing
