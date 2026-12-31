import GeneralDeltaIP.ContactReduction.Split
import GeneralDeltaIP.TimeChoice.Results

/-! # Counting heavy reference paths for one chosen linkage -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Flow.Tracks

open Finset Matrix Module Cap
open scoped Classical

open DirectedPaths LinkageWall FenceClosure

variable {I V : Type} {f : I → Dart V} {D G H : Digraph (State V)}
  {x y : State V} {S : Finset (State V)} {R : Finset V} {u : State V → ℤ}
  {n r m b c z K : ℕ} {P : Linkage D m} {Q : Linkage D r}

def allowance (K m : ℕ) := 3*m + 2 * (2^m * (K*m))

theorem count_heavy [Fintype V] (sparse : SparseSheet f R b c z K) (hz : 0 < z)
    (region : D ≤ inside f R) (anc : Anchored f R b c Q)
    (timed : Timed Q.arcGraph u P) (min : RelMinimal P (selectQuiet Q u).arcGraph) :
    (heavy P Q (2*z)).card ≤ allowance K m := by
  let E := (quiet Q u).orderEmbOfFin rfl
  let F := selectQuiet Q u
  let A (d) := sideHits P F z (side u d)
  have bound (d) : (A d).card ≤ 2^m * (K*m) :=
    sideCount sparse hz region (anc.pick E.toEmbedding) (pick_arcs Q _)
      (clean_quiet Q u) timed min d
  have sub : heavy P Q (2*z) ⊆ exceptional P Q u ∪ (A true ∪ A false).image E := by
    intro j hj
    by_cases bad : j ∈ exceptional P Q u
    · exact mem_union_left _ bad
    have good : j ∈ quiet Q u := by
      apply mem_sdiff.mpr
      refine ⟨mem_univ _,?_⟩
      intro yes
      obtain ⟨x,mx,lo,hi,lt⟩ := (mem_filter.mp yes).2
      exact bad (mem_filter.mpr ⟨mem_univ _,x,mx,lo,hi,Or.inl lt⟩)
    obtain ⟨i,rfl⟩ : j ∈ Set.range E := by unfold E; rw [range_orderEmbOfFin]; exact good
    have hit : i ∈ heavy P F (2*z) := mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hj).2⟩
    have clear : i ∉ exceptional P F u := fun h ↦ bad
      (mem_filter.mpr ⟨mem_univ _,(mem_filter.mp h).2⟩)
    exact mem_union_right _ (mem_image.mpr ⟨i,either_side hit clear,rfl⟩)
  have cost : (exceptional P Q u).card ≤ 3*m := timeExceptions timed
  have both := (card_union_le _ _).trans (add_le_add (bound true) (bound false))
  rw [allowance,two_mul (2^m * (K*m))]
  exact (card_le_card sub).trans ((card_union_le _ _).trans
    (add_le_add cost (card_image_le.trans both)))

theorem allowance_mono (K : ℕ) : Monotone (allowance K) := by
  intro a b h
  exact add_le_add (Nat.mul_le_mul_left _ h) (Nat.mul_le_mul_left _
    (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) h) (Nat.mul_le_mul_left _ h)))

end GroupOptimization.GeneralDeltaIP.Flow.Tracks
