import GeneralDeltaChallenges.Paper3Sparse

/-!
# Compressing a grid axis while preserving specified singleton cells
-/

noncomputable section

set_option autoImplicit false

namespace GroupOptimization.GeneralDeltaIP.Paper.S3

namespace Sparse

open Binary Function Matrix Replication
open Module (finrank)
open scoped Classical

variable {K E V I J W M F R : Type} [Field K] {m n p q k c r t s L h : ℕ}

open Grid (Vertex)
open Interior (left right)
open Finset
open BoxGrid (Bridge Tied Distinct)
open Wall (Site Link lo hi kept)
open Tracks (col row Mark owner inside)
open Perimeter (spacing stripWidth usable ratio)
open Subdivision (source target Steps)


/-- Heights increase by zero or one. We reserve all unit cuts adjacent
to a protected coordinate and extending m steps to its right. -/
structure AxisMap (n k m : ℕ) (P : Finset ℕ) where
  f : ℕ → ℕ
  first : f 0 = 1
  last : f n = k
  mono : Monotone f
  step : ∀ i, f (i+1) ≤ f i + 1
  exactStep : ∀ i ∈ insert 0 P, ∀ j < n, i ≤ j+1 → j < i+m → f (j+1) = f j + 1

theorem compress (n k m : ℕ) (P : Finset ℕ)
    (room : (P.card+1)*(m+1) < k) (fit : k ≤ n+1) : Nonempty (AxisMap n k m P) := by
  let T := ((insert 0 P) ×ˢ range (m+1)).image (fun p ↦ p.1-1+p.2)
  let S := T ∩ range n
  have sub : S ⊆ range n := inter_subset_right
  have few : S.card ≤ k-1 := by
    apply (card_le_card (show S ⊆ T from inter_subset_left)).trans
    refine card_image_le.trans ?_
    rw [card_product,card_range]
    exact (Nat.mul_le_mul_right _ (card_insert_le ..)).trans (by omega)
  obtain ⟨D,sd,dn,num⟩ := exists_subsuperset_card_eq sub few (by rw [card_range]; omega)
  let f (i : ℕ) := (D.filter (· < i)).card + 1
  have rise (i : ℕ) : f (i+1) = f i + (if i ∈ D then 1 else 0) := by
    by_cases hi : i ∈ D
    · have eq : D.filter (· < i+1) = insert i (D.filter (· < i)) := by
        ext j
        simp only [mem_insert,mem_filter]
        by_cases hj : j = i
        · simp [hj,hi]
        rw [or_iff_right hj]
        constructor <;> intro h <;> exact ⟨h.1,by omega⟩
      unfold f
      rw [eq]
      simp [hi]
    have eq : D.filter (· < i+1) = D.filter (· < i) := by
      apply filter_congr
      intro j hj
      have ne : j ≠ i := fun e ↦ hi (e ▸ hj)
      omega
    unfold f
    rw [eq]
    simp [hi]
  refine ⟨⟨f,by simp [f],?_,monotone_nat_of_le_succ (fun i ↦ by rw [rise] <;> omega),?_,?_⟩⟩
  · have eq : D.filter (· < n) = D := filter_eq_self.mpr (fun j h ↦ mem_range.mp (dn h))
    simp only [f,eq,num]
    omega
  · intro i
    rw [rise]
    split <;> omega
  intro i hi j hj lo high
  have use : j ∈ D := by
    apply sd
    exact mem_inter.mpr ⟨mem_image.mpr ⟨(i,j-(i-1)),
      mem_product.mpr ⟨hi,mem_range.mpr (by omega)⟩,by dsimp; omega⟩,mem_range.mpr hj⟩
  rw [rise,ite_eq_left use]

namespace AxisMap

variable {P : Finset ℕ} (x : AxisMap n k m P)

theorem bounds (i : ℕ) (hi : i ≤ n) : 1 ≤ x.f i ∧ x.f i ≤ k :=
  ⟨x.first ▸ x.mono (Nat.zero_le i),(x.mono hi).trans_eq x.last⟩

theorem cut (j : ℕ) (lo : 1 ≤ j) (hi : j < k) :
    ∃ i < n, x.f i = j ∧ x.f (i+1) = j+1 := by
  have hit (l) (large : j < x.f l) : ∃ i < l, x.f i = j ∧ x.f (i+1) = j+1 := by
    induction l with
    | zero => rw [x.first] at large; omega
    | succ l ih =>
      by_cases h : j < x.f l
      · obtain ⟨i,lt,eq⟩ := ih h
        exact ⟨i,by omega,eq⟩
      have := x.step l
      exact ⟨l,by omega,by omega,by omega⟩
  exact hit n (by rwa [x.last])

theorem onto (j : ℕ) (lo : 1 ≤ j) (hi : j ≤ k) : ∃ i ≤ n, x.f i = j := by
  rcases hi.eq_or_lt with rfl | lt
  · exact ⟨n,le_rfl,x.last⟩
  obtain ⟨i,lt,eq,_⟩ := x.cut j lo lt
  exact ⟨i,lt.le,eq⟩

theorem fixed (pos : 0 < m) {i j : ℕ} (hi : i ∈ P)
    (hin : i ≤ n) (hjn : j ≤ n) (eq : x.f j = x.f i) : j = i := by
  rcases lt_trichotomy j i with h|h|h
  · have a := x.exactStep i (mem_insert_of_mem hi) (i-1) (by omega) (by omega) (by omega)
    rw [Nat.sub_add_cancel (by omega)] at a
    have := x.mono (show j ≤ i-1 by omega)
    omega
  · exact h
  have a := x.exactStep i (mem_insert_of_mem hi) i (by omega) (by omega) (by omega)
  have := x.mono (show i+1 ≤ j by omega)
  omega

theorem spread {i j : ℕ} (hi : i ∈ insert 0 P) (gap : i+m ≤ j) (hjn : j ≤ n) :
    x.f i + m ≤ x.f j := by
  have rise (t) (le : t ≤ m) : x.f (i+t) = x.f i + t := by
    induction t with
    | zero => simp
    | succ t ih =>
      rw [← Nat.add_assoc,x.exactStep i hi (i+t) (by omega) (by omega) (by omega),
        ih (by omega),Nat.add_assoc]
  exact (rise m le_rfl).symm.le.trans (x.mono gap)

theorem interior {i : ℕ} (hi : i ∈ P) (low : m ≤ i) (high : i+m ≤ n) :
    m+1 ≤ x.f i ∧ x.f i + m ≤ k := by
  have a := x.spread (mem_insert_self _ _) (show 0+m ≤ i by omega) (by omega)
  rw [x.first] at a
  exact ⟨by omega,(x.spread (mem_insert_of_mem hi) high le_rfl).trans_eq x.last⟩

end AxisMap

end Sparse

end GroupOptimization.GeneralDeltaIP.Paper.S3
