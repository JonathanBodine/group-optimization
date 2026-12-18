import GroupOptimization.Verifier.Shape
import GroupOptimization.Statements.LaminarTrees
import GroupOptimization.Matroid.BinaryRegular

/-!
# Matrix leaves of the candidate certificate

It suffices to check total unimodularity at rank at most five.
Parallel extension of the R10 representation does not increase rank.
No class labels or matroid structure are needed by this test.
-/

namespace GroupOptimization.Verifier

open Polyhedra StarRefinement LaminarTrees Matrix

variable {e : ℕ}

def Small : Display e → Prop
  | .graphic .. | .cographic .. => True
  | .matrix _ A => (A.map (Int.castRingHom ℚ)).rank ≤ 5 ∧ TotallyUnimodular A

theorem Small.valid {d : Display e} (h : Small d) : Valid d := by
  cases d with
  | graphic _ _ | cographic _ _ => trivial
  | matrix _ _ => exact h.2

theorem rank_rep {K : Type} [Field K] {r : ℕ} {A : Mat K r e} {M : Matroid (Fin e)}
    (hm : BinaryMatroids.Represents A M) (he : M.E = Set.univ) :
    A.rank = BinaryMatroids.rank M Set.univ := by
  rw [BinaryMatroids.rank_columns hm (by rw [he]), Set.image_univ, rank_eq_finrank_span_cols]

variable {T : SumTree} {b : Bag} {M : Matroid (Fin b.edges)}

theorem display_spec {d : Display b.edges} {s : Supplement d}
    (ht : TotallyUnimodular (block d s).matrix)
    (hm : SignedSums.RepresentsAll (block d s).matrix M) (hs : DisplaySpec T b M d s) :
    Small d ∧ ∀ y, Local d y ↔ (block d s).matrix *ᵥ y = 0 := by
  cases d with
  | graphic _ _ => exact ⟨trivial,fun y ↦ (hs.2.1 y).symm⟩
  | cographic _ _ => exact ⟨trivial,fun y ↦ (hs.2.2.1 y).symm⟩
  | matrix r A =>
    refine ⟨⟨?_,ht⟩,fun _ ↦ Iff.rfl⟩
    change SignedSums.RepresentsAll A M at hm
    have hr := hs.1.2
    change (A.map (fun z ↦ (z : ℚ))).rank ≤ 5
    rw [rank_rep hm.2 hm.1, ← rank_rep hr hm.1]
    exact (rank_le_card_height _).trans (Fintype.card_fin _).le

theorem small_of_spec {s : Supplement b.rep} (hs : BagSpec T b s) : Small b.rep := by
  obtain ⟨ht,M,hm,_,_,hd⟩ := hs
  exact (display_spec ht hm hd).1

theorem spec_at {o : Output} {r n : ℕ} {A : Mat ℤ r n} (h : o.Correct A)
    (hb : b ∈ o.tree.bags) : ∃ s, BagSpec o.tree b s := by
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hb
  exact ⟨_, h.2.2.2 i⟩

end GroupOptimization.Verifier
