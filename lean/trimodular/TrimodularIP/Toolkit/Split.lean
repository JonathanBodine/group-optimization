import TrimodularIP.Toolkit.SplitStep

/-! # Correctness of successive largest equal parts -/

set_option autoImplicit false
noncomputable section

namespace GroupOptimization.TrimodularIP.Toolkit

open Matrix Finset Function Polyhedra IP GroupConstrainedIP Certificates GroupSFM GroupSFM.Machine
open scoped Classical

variable {m n : ℕ} {A : Mat ℤ m n} {a b : Vec ℤ m} {l u c z : Vec ℤ n}
  {x : Vec ℚ n}
open Representatives Sites Circuits RepresentativeCode
variable {p k : ℕ} {S U : Finset (Fin n)}

def Partitions (A : Mat ℤ m n) (S : Finset (Fin n)) (p : ℕ)
    (C : Fin p → Finset (Fin n)) :=
  (∀ j, C j ⊆ S) ∧ (∀ j k, j ≠ k → Disjoint (C j) (C k)) ∧
    (∀ i ∈ S, ∃ j, i ∈ C j) ∧
    ∀ j, ∀ x ∈ null A, ∑ i ∈ C j, x i = (∑ i ∈ S, x i) / (p : ℝ)

namespace SplitInput

variable (H : SplitInput A S p)

def rest : (j : ℕ) → {U // Balance A S p (p-j) U}
  | 0 => ⟨S,H.initial⟩
  | j+1 =>
    if hj : j < p then
      let v := rest j
      ⟨v.val \ H.part v.property (Nat.sub_pos_of_lt hj),
        by rw [← Nat.sub_sub]; exact H.next_spec v.property (Nat.sub_pos_of_lt hj)⟩
    else
      ⟨∅,by intro x _; simp [Nat.sub_eq_zero_of_le (show p ≤ j+1 by omega)]⟩

def pieces (j : Fin p) := H.part (H.rest j.val).property (Nat.sub_pos_of_lt j.isLt)

theorem rest_step {j : ℕ} (hj : j < p) : (H.rest (j+1)).val =
    (H.rest j).val \ H.pieces ⟨j,hj⟩ := by
  rw [rest,dite_eq_left hj]
  rfl

theorem rest_sub (j : Fin p) : H.pieces j ⊆ (H.rest j.val).val :=
  (H.part_spec _ _).1

theorem rest_mono {i j : ℕ} (h : i ≤ j) (hj : j ≤ p) : (H.rest j).val ⊆ (H.rest i).val := by
  induction j, h using Nat.le_induction with
  | base => exact subset_rfl
  | succ j h ih =>
    rw [H.rest_step hj]
    exact sdiff_subset.trans (ih (by omega))

theorem rest_empty : (H.rest p).val = ∅ := by
  let j := p - 1
  have hp := H.pos
  have hj : j < p := by unfold j; omega
  have he : (H.rest (j+1)).val = ∅ := by
    rw [H.rest_step hj,pieces]
    rw [(H.part_spec _ _).2.2 (show p-j = 1 by unfold j; omega),sdiff_self]
    rfl
  rwa [show j+1 = p by unfold j; omega] at he

theorem ordered {i j : Fin p} (h : i < j) : Disjoint (H.pieces i) (H.pieces j) := by
  have hs := (H.rest_sub j).trans (H.rest_mono (show i.val+1 ≤ j.val from h) j.isLt.le)
  rw [H.rest_step i.isLt] at hs
  exact disjoint_left.mpr fun _ ha hb ↦ (mem_sdiff.mp (hs hb)).2 ha

theorem covered {i} (hi : i ∈ S) (k : ℕ) (hk : k ≤ p) :
    i ∈ (H.rest k).val ∨ ∃ j, i ∈ H.pieces j := by
  induction k with
  | zero => exact .inl hi
  | succ k ih =>
    rw [H.rest_step hk]
    rcases ih (by omega) with hm|ho
    · by_cases h : i ∈ H.pieces ⟨k,hk⟩
      · exact .inr ⟨_,h⟩
      exact .inl (mem_sdiff.mpr ⟨hm,h⟩)
    exact .inr ho

theorem partitions : Partitions A S p H.pieces := by
  refine ⟨fun j ↦ (H.rest_sub j).trans (H.rest_mono (Nat.zero_le j.val) j.isLt.le),?_,?_,?_⟩
  · intro i j hij
    rcases lt_or_gt_of_ne hij with h|h
    · exact H.ordered h
    exact (H.ordered h).symm
  · intro i hi
    simpa [H.rest_empty] using H.covered hi p le_rfl
  intro j x hx
  rw [pieces,(H.part_spec _ _).2.1 x hx,Nat.cast_one,one_mul,
    smul_dotProduct,smul_eq_mul,marks_dot,div_eq_inv_mul]

end SplitInput

end GroupOptimization.TrimodularIP.Toolkit
