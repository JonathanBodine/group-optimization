import Challenges.DeltaModularIP.Shared.Matroids
import Challenges.DeltaModularIP.Shared.ReadoutBounds
import GroupOptimization.DeltaModularIP.Defs
import GroupOptimization.DeltaModularIP.Shared.CoordinateMinors

noncomputable section

namespace GroupOptimization.DeltaModularIP

open Module Matrix Function GroupSFM.Machine
open scoped Classical
open GroupOptimization.DeltaModularIP renaming pin → pinned
open BinaryReduction

variable {E : Type} [Fintype E]

open Shared

section TreeCounts

variable {n b l : ℕ} (T : SumTree (Fin n) b l)

theorem signedSumTrees_aux_across (j : Fin l) (s t : Bool) :
    endpoint T.tree j t ∈ T.subtree j s ↔ t = s := by
  cases s <;> cases t <;> simp [SumTree.subtree,endpoint,T.tree.inside,T.tree.outside]

theorem signedSumTrees_aux_equal {X : Type} (T : SumTree X b l)
    (j : Fin l) (s : Bool) {k : Fin l} (ne : j ≠ k) :
    T.tree.parent k ∈ T.subtree j s ↔ T.tree.child k ∈ T.subtree j s := by
  cases s <;> simp [SumTree.subtree,T.tree.cut j k ne]

end TreeCounts

section TreeLifts

variable {m n r b l : ℕ} {A : Matrix (Fin m) (Fin n) ℤ}

/-- Reduction of an integral kernel vector gives a binary cycle. -/
theorem signedSumTrees_aux_reduce {x : Fin n → ℤ} (h : A *ᵥ x = 0) :
    (fun e ↦ (x e : ZMod 2)) ∈ binaryCycles A := by
  change A.map (Int.castRingHom (ZMod 2)) *ᵥ (Int.castRingHom (ZMod 2) ∘ x) = 0
  funext i
  rw [← RingHom.map_mulVec,h]
  simp

theorem signedSumTrees_aux_lift (tu : TU A) {x} (hx : x ∈ binaryCycles A) :
    ∃ y : Fin n → ℤ, A *ᵥ y = 0 ∧ (∀ i, (y i : ZMod 2) = x i) ∧
      ∀ i, Polyhedra.Ternary (y i) := by
  obtain ⟨y,h,hy⟩ := Verifier.binary_signing tu (Triangular.digits x) (by
    have eq : (fun e ↦ (Triangular.digits x e : ZMod 2)) = x :=
      funext (Triangular.cast_digits x)
    rw [eq]
    exact hx)
  refine ⟨y,hy,fun i ↦ ?_,fun i ↦ (h i).1⟩
  exact ((ZMod.intCast_eq_intCast_iff' _ _ 2).mpr (h i).2).trans (Triangular.cast_digits x i)

end TreeLifts

section SignedConstruction

open binaryDecomposition_aux_view GroupSFM.Machine.Run LaminarTrees
open StarRefinement (Bag Link Display)
open private key_owner label_at_end triangle_flow circulation from GroupOptimization.TU.StarRefinement
open private triangle_line from GroupOptimization.TU.LaminarTreeAlg

structure signedSumTrees_aux_data where
  k : ℕ
  n : ℕ
  A : Matrix (Fin k) (Fin n) ℤ
  pos : 1 ≤ n
  o : Output
  h : o.Correct A

variable (D : signedSumTrees_aux_data)

open private mem_binary_span no_cocircuit span_survivors circuit_subsum from GroupOptimization.Matroid.Sums
open private action_eq_support_sum toFinset_sum_eq from GroupOptimization.TU.SignedFactorization

theorem signedSumTrees_aux_outflow {v e} (G : Polyhedra.Digraph v e) (x : Fin e → ℤ) :
    G.incidence *ᵥ x = 0 ↔ G.outflow x = 0 := by
  have eq : G.incidence *ᵥ x = -G.outflow x := by
    funext i
    rw [Matrix.mulVec]
    simp [ArcEndpoints.outflow,GroupConstrainedIP.contribution,Polyhedra.Digraph.incidence,
      dotProduct,sub_mul,ite_mul,Finset.sum_sub_distrib]
  rw [eq,neg_eq_zero]

end SignedConstruction
end GroupOptimization.DeltaModularIP
end
