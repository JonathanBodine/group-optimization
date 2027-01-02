import TrimodularIP.BitCode.TreeCode

/-!
# Reading a branch from an index in base m+1
-/

noncomputable section

namespace GroupOptimization.TrimodularIP.Nearby

open Matrix Circuits Polyhedra IP GroupConstrainedIP GroupSFM GroupSFM.Machine Finset Margin UnitBox
open scoped Classical



namespace Node
variable (A : Node)

theorem count_pos : 0 < A.count := Nat.zero_lt_succ _

def next (p : ℕ × Node) : ℕ × Node :=
  (p.1 / p.2.count, p.2.child ⟨p.1 % p.2.count,Nat.mod_lt _ p.2.count_pos⟩)

def walk (k d : ℕ) : ℕ × Node := next^[d] (k,A)

theorem walk_zero (k : ℕ) : A.walk k 0 = (k,A) := rfl

theorem walk_step (k d : ℕ) : A.walk k (d+1) = next (A.walk k d) :=
  Function.iterate_succ_apply' next d _

theorem same (k d : ℕ) : (A.walk k d).2.I = A.I := by
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [walk_step]
    exact ih

theorem smaller (k d : ℕ) : (A.walk k d).1 ≤ k := by
  induction d with
  | zero => exact le_rfl
  | succ d ih =>
    rw [walk_step]
    exact (Nat.div_le_self _ _).trans ih

theorem leading (j : Fin A.count) (k d : ℕ) :
    A.walk (j.val + A.count * k) (d+1) = (A.child j).walk k d := by
  have h : next (j.val + A.count * k,A) = (k,A.child j) := by
    simp [next,Nat.add_mul_div_left _ _ A.count_pos,Nat.div_eq_of_lt j.isLt,
      Nat.mod_eq_of_lt j.isLt]
  unfold walk
  rw [Function.iterate_succ_apply,h]

/-- The traversal reaches every leaf of the counted tree. -/
theorem every (d : ℕ) (h : ∀ k : Fin (A.count^d), (A.walk k.val d).2.reply 0 Job.miss) :
    A.reply d Job.miss := by
  induction d generalizing A with
  | zero => exact h ⟨0,by simp⟩
  | succ d ih =>
    apply A.miss_all
    intro j
    apply ih (A.child j)
    intro k
    have hk : k.val < A.count ^ d := k.isLt
    have hj : j.val + A.count * k.val < A.count ^ (d+1) := by
      rw [pow_succ']
      have := Nat.mul_le_mul_left A.count hk
      rw [Nat.mul_succ] at this
      omega
    rw [← A.leading]
    exact h ⟨_,hj⟩

def register (p : ℕ × Node) := Value.pair (.idx p.1) p.2.source

theorem size_source :
    size A.source = size A.I.src + ((A.I.m + A.I.m) + 1) + 1 := by
  simp [source,size,Value.mask,Value.words,Value.width,Finset.sum_const,Finset.card_univ,
    Fintype.card_fin]
  omega

theorem storage (k d : ℕ) :
    size (register (A.walk k d)) ≤ size (register (k,A)) := by
  have he : size (A.walk k d).2.source = size A.source := by
    rw [size_source,size_source,same]
  have hr (p : ℕ × Node) : size (register p) = p.1 + size p.2.source + 2 := by
    simp only [register,size,Value.words,Value.width]
    omega
  rw [hr,hr,he]
  exact Nat.add_le_add_right (Nat.add_le_add_right (A.smaller k d) _) _

end Node

end GroupOptimization.TrimodularIP.Nearby
