import Transition.SmallActivityBridgeFrond
import Transition.SmallActivityBridgeFamily
namespace Transition.Table.Heap
noncomputable section
open Classical BranchFiltration
variable {b : ℕ} (hb : 0 < b)

def extend (i : Fin b) : ℕ → ℕ
  | 0 => i.val+1
  | n+1 => child b (extend i (n/b)) ⟨n%b,Nat.mod_lt n hb⟩
  termination_by n => n
  decreasing_by exact Nat.lt_succ_of_le (Nat.div_le_self _ _)

theorem extend_child (i : Fin b) (u : ℕ) (j : Fin b) :
    extend hb i (child b u j) = child b (extend hb i u) j := by
  have hn : 0 < child b u j := by unfold child;omega
  obtain ⟨z,hz⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  have he := (siblings_are_a_partition hb (show 0 < z+1 by omega)).unique
    (y₁:=(u,j)) (y₂:=(z/b,⟨z%b,Nat.mod_lt _ hb⟩))
    hz (by simpa [parentOf] using child_parent hb (show 0 < z+1 by omega))
  have h₁ : u = z/b := congrArg Prod.fst he
  have h₂ : j = (⟨z%b,Nat.mod_lt _ hb⟩ : Fin b) := congrArg Prod.snd he
  rw [hz,extend,h₁,h₂]

theorem extend_pos (i : Fin b) (n : ℕ) : 0 < extend hb i n := by
  cases n <;> rw [extend] <;> simp [child] <;> omega

include hb in
theorem child_injective {m n : ℕ} {i j : Fin b} (he : child b m i = child b n j) :
    m = n ∧ i = j := by
  have hp : 0 < child b n j := by unfold child;omega
  have hu := (siblings_are_a_partition hb hp).unique (y₁:=(m,i)) (y₂:=(n,j)) he rfl
  exact Prod.mk.inj hu

theorem extend_inj {n m : ℕ} {i j : Fin b} (h : extend hb i n = extend hb j m) :
    i = j ∧ n = m := by
  induction n using Nat.strong_induction_on generalizing m with
  | h n ih =>
   cases n with
   | zero =>
    rw [extend] at h
    cases m with
    | zero => rw [extend] at h;exact ⟨Fin.ext (Nat.succ.inj h),rfl⟩
    | succ m =>
      rw [extend,child] at h
      have ht := Nat.le_mul_of_pos_right b (extend_pos hb j (m/b))
      omega
   | succ n =>
    rw [extend] at h
    cases m with
    | zero =>
      rw [extend] at h
      unfold child at h
      have ht := Nat.le_mul_of_pos_right b (extend_pos hb i (n/b))
      omega
    | succ m =>
      rw [extend] at h
      have hh := child_injective hb h
      have hm : n%b = m%b := congrArg Fin.val hh.2
      have hp := ih (n/b) (Nat.lt_succ_of_le (Nat.div_le_self _ _)) hh.1
      have he := Nat.mod_add_div n b
      rw [hp.2,hm,Nat.mod_add_div] at he
      exact ⟨hp.1,by omega⟩
theorem extend_onto (n : ℕ) (hn : 0 < n) : ∃ i m, extend hb i m = n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    obtain ⟨⟨k,j⟩,he,_⟩ := siblings_are_a_partition hb hn
    change child b k j = n at he
    subst n
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · exact ⟨j,0,by rw [extend,child];omega⟩
    obtain ⟨i,m,hm⟩ := ih k (child_gt hb _ _) hk
    exact ⟨i,child b m j,by rw [extend_child,hm]⟩

def descendant (i : Fin b) (n : ℕ) := extend hb i (n+1)-1

theorem descendant_succ (i : Fin b) (n : ℕ) : descendant hb i n + 1 = extend hb i (n+1) :=
  Nat.sub_add_cancel (extend_pos hb i (n+1))

theorem descendant_child (i j : Fin b) :
    descendant hb i j.val = b*(i.val+1)+j.val := by
  apply Nat.succ.inj
  simp only [Nat.succ_eq_add_one]
  rw [descendant_succ,show j.val+1 = child b 0 j by rw [child,mul_zero];omega,extend_child,
    extend,child]
  omega

theorem descendant_nested (i : Fin b) (u : ℕ) (j : Fin b) :
    descendant hb i (b*(u+1)+j.val) = b*(descendant hb i u+1)+j.val := by
  apply Nat.succ.inj
  simp only [Nat.succ_eq_add_one]
  rw [descendant_succ,show b*(u+1)+j.val+1 = child b (u+1) j by unfold child;omega,
    extend_child,descendant_succ,child]
  omega

theorem descendant_split :
    Function.Bijective (fun p : Fin b × Option ℕ => p.2.elim p.1.val (descendant hb p.1)) := by
  let code := fun z : Option ℕ => z.elim 0 Nat.succ
  have he (i : Fin b) (z : Option ℕ) :
      z.elim i.val (descendant hb i) + 1 = extend hb i (code z) := by
    cases z with
    | none => exact (show extend hb i 0 = i.val+1 by rw [extend]).symm
    | some n => exact descendant_succ hb i n
  constructor
  · rintro ⟨i,x⟩ ⟨j,y⟩ h
    obtain ⟨rfl,h'⟩ := extend_inj hb ((he i x).symm.trans ((congrArg Nat.succ h).trans (he j y)))
    cases x <;> cases y <;> simp_all [code]
  intro n
  obtain ⟨i,m,hm⟩ := extend_onto hb (n+1) (Nat.succ_pos _)
  cases m with
  | zero => exact ⟨(i,none),Nat.succ.inj ((he i none).trans hm)⟩
  | succ m => exact ⟨(i,some m),Nat.succ.inj ((he i (some m)).trans hm)⟩
end
end Transition.Table.Heap
#print axioms Transition.Table.Heap.descendant_split