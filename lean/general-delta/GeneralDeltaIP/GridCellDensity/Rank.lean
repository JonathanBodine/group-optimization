import GeneralDeltaChallenges.GridCells
import GeneralDeltaIP.GridDirect.Results
import GeneralDeltaIP.GridFewTypes.Nullity
import GeneralDeltaIP.GridTrim.Results

/-! # Rank of the dual readings on a selected family of circuits -/

namespace GroupOptimization.GeneralDeltaIP.Grid.Cells

open Binary Relations Mark Block
open scoped Classical

variable {E : Type} [Fintype E] {U : Space E} {P Q : Set (Set E)} {I : Set E}

/-- Restrict the dual words to the union of the selected circuits and the
test columns. In the primal this pins all other circuit labels. -/
theorem rank (dir : Direct U P) (sub : Q ⊆ P) (off : Disjoint (⋃₀ P) I) :
    rk (center (dual U) ((⋃₀ P) ∪ I)ᶜ) ((⋃₀ Q) ∪ I) ≤ Q.ncard + I.ncard := by
  let A := ⋃₀ (P \ Q)
  have union : A ∪ ⋃₀ Q = ⋃₀ P := by
    unfold A
    rw [← Set.sUnion_union,Set.sdiff_union_of_subset sub]
  have sep : Disjoint A (⋃₀ Q) := by
    apply Set.disjoint_left.mpr
    rintro i ⟨C,⟨c,nq⟩,ic⟩ ⟨D,d,id⟩
    exact Set.disjoint_left.mp (dir.apart C c D (sub d) (fun eq ↦ nq (eq.symm ▸ d))) ic id
  have dis := Set.disjoint_union_right.mpr
    ⟨sep,off.mono_left (show A ⊆ ⋃₀ P from Set.sUnion_mono Set.sdiff_subset)⟩
  have proj := projectedNullity U A ((⋃₀ Q) ∪ I) dis
  rw [← Set.union_assoc,union] at proj
  rw [← proj]
  let V := center U A
  have kept : Direct V Q := by
    have pin := (pinDirect U P dir).2 (P \ Q) Set.sdiff_subset
    have eq : P \ (P \ Q) = Q := by
      ext C
      have : C ∈ Q → C ∈ P := fun c ↦ sub c
      simp only [Set.mem_sdiff]
      tauto
    rwa [eq] at pin
  have base := Few.whole_bound kept.toPieces kept.bundle.whole
  have mono := Linking.mono V (show (⋃₀ Q) ⊆ (⋃₀ Q) ∪ I from Set.subset_union_left)
  have total := Set.ncard_union_le (⋃₀ Q) I
  change nullity V _ ≤ _
  unfold nullity at base ⊢
  omega

end GroupOptimization.GeneralDeltaIP.Grid.Cells
