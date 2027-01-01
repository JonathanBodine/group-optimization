import GeneralDeltaIP.Paper3.SparseInterior
import GeneralDeltaIP.Paper3.Prediction

/-!
# Supports of all sparse errors and row-rank conversions
-/

noncomputable section

set_option autoImplicit false

namespace GroupOptimization.GeneralDeltaIP.Paper.S3

namespace Sparse

open Binary Function Matrix Replication
open Module (finrank)
open scoped Classical

variable {K E V I J W M F R : Type} [Field K] {m n p q k c r t s L h : ℕ}
variable {U X : Code K E} {Y : Code K I} {Z : Code K J} {C : Finset K}

open Finset
variable {a b z : E → V} {A : I → V → K} {q' : V → W} {T X' Y' : Set V}

open Submodule Module
variable [Fintype V] [Fintype I]

def wt (x : Word K V) := (Function.support x).ncard

def SmallCorrection (A : I → Word K V) (S : Set V) (k : ℕ) :=
  ∃ U : Code K S, finrank K U ≤ k ∧
    ∀ i, ∃ x ∈ U, wt (restrictions A S i - x) ≤ 1

theorem row_rank (M : Matrix I V K) :
    M.rank = Fintype.card I ↔ LinearIndependent K M.row := by
  rw [Matrix.rank_eq_finrank_span_row,linearIndependent_iff_card_eq_finrank_span,eq_comm]
  rfl

theorem rank_bound {M : Matrix I V K} {U : Code K V}
    (mem : ∀ i, M.row i ∈ U) : M.rank ≤ finrank K U := by
  rw [Matrix.rank_eq_finrank_span_row]
  exact Submodule.finrank_mono (span_le.mpr (Set.range_subset_iff.mpr mem))

theorem wt_sub (x y : Word K V) : wt (x-y) ≤ wt x + wt y := by
  refine le_trans (Set.ncard_le_ncard (t := Function.support x ∪ Function.support y) ?_)
    (Set.ncard_union_le _ _)
  intro i hi
  by_contra! bad
  simp only [Set.mem_union,mem_support,not_or,not_not] at bad
  exact hi (by simp [bad.1,bad.2])

omit [Fintype V] [Fintype I] in
private theorem union_bound (B : Set (Word K V)) (finite : B.Finite) (k : ℕ)
    (small : ∀ x ∈ B, wt x ≤ k) [Fintype V] :
    (⋃ x ∈ B, Function.support x).ncard ≤ B.ncard * k := by
  induction B, finite using Set.Finite.induction_on with
  | empty => simp
  | @insert x B hx fin ih =>
    rw [Set.biUnion_insert, Set.ncard_insert_of_notMem hx fin, Nat.succ_mul, add_comm (B.ncard * k)]
    exact (Set.ncard_union_le _ _).trans (Nat.add_le_add (small x (Set.mem_insert _ _))
      (ih fun y hy ↦ small y (Set.mem_insert_of_mem _ hy)))

theorem cover (U : Code K V) (k : ℕ) :
    ∃ S : Set V, S.ncard ≤ k * finrank K U ∧ ∀ x ∈ U, wt x ≤ k → Function.support x ⊆ S := by
  let T := {x : Word K V | x ∈ U ∧ wt x ≤ k}
  obtain ⟨B,sub,_,spans,ind⟩ := exists_linearIndepOn_extension
    (linearIndepOn_empty K (id : Word K V → Word K V)) (Set.empty_subset T)
  rw [Set.image_id, Set.image_id] at spans
  have hi : LinearIndependent K (Subtype.val : B → Word K V) := ind
  letI : Finite B := hi.finite
  letI : Fintype B := Fintype.ofFinite B
  have rank : B.ncard ≤ finrank K U := by
    rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card, ← finrank_span_eq_card hi,
      Subtype.range_coe]
    exact Submodule.finrank_mono (span_le.mpr fun _ h ↦ (sub h).1)
  refine ⟨⋃ x ∈ B, Function.support x, ?_, ?_⟩
  · rw [Nat.mul_comm k]
    exact (union_bound B B.toFinite k fun _ h ↦ (sub h).2).trans (Nat.mul_le_mul_right k rank)
  intro x hx light v hv
  by_contra miss
  have zero : span K B ≤ LinearMap.ker (LinearMap.proj v : Word K V →ₗ[K] K) := by
    apply span_le.mpr
    intro y hy
    exact LinearMap.mem_ker.mpr (by_contra fun ne ↦ miss (Set.mem_biUnion hy ne))
  exact hv (LinearMap.mem_ker.mp (zero (spans ⟨hx,light⟩)))

end Sparse

end GroupOptimization.GeneralDeltaIP.Paper.S3
