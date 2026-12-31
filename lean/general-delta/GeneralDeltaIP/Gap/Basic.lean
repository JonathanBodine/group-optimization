import GeneralDeltaChallenges.Gap
import GeneralDeltaIP.Descent.Basic
import GeneralDeltaIP.Flags.Grade
import GeneralDeltaIP.Packing.Transfer
import GeneralDeltaIP.Triangular.Bounds

/-! # Rank bounds for arbitrary minors and active gaps

The section extended by zero lies inside the original binary space.
Its codimension is the rank of the contracted labels. Dualizing gives
the cost of deletion. We delete first to use the existing grade indexing.
-/

set_option autoImplicit false

namespace GroupOptimization.GeneralDeltaIP

open Binary Replication Triangular Function Module

variable {ι : Type} [Fintype ι] (U : Submodule (ZMod 2) (ι → ZMod 2))

namespace Binary

theorem regularDistance_le_sectionSpace_add_rank (S : Set ι) :
    regularDistance U ≤ regularDistance (sectionSpace U S) +
      finrank (ZMod 2) (project U Sᶜ) := by
  have h : cutSum S (sectionSpace U S) ⊥ ≤ U := by
    intro x hx
    obtain ⟨hs, hz⟩ := mem_cutSum.mp hx
    exact cutSum_sectionSpace_le U S
      (mem_cutSum.mpr ⟨hs, (bot_le : ⊥ ≤ sectionSpace U Sᶜ) hz⟩)
  have hd := regularDistance_triangle U (cutSum S (sectionSpace U S) ⊥)
  rw [distance_comm, distance_of_le h, finrank_cutSum, finrank_bot] at hd
  have hb := regularDistance_cutSum_le S (sectionSpace U S) ⊥
  rw [regular_bot.zero] at hb
  have := finrank_sectionSpace_add_finrank_project U S
  omega

theorem regularDistance_le_project_add_rank (S : Set ι) :
    regularDistance U ≤ regularDistance (project U S) +
      finrank (ZMod 2) (project (dual U) Sᶜ) := by
  classical
  simpa only [← dual_project, regularDistance_dual] using
    regularDistance_le_sectionSpace_add_rank (dual U) S

end Binary

/-- Projecting inside B to labels from C costs at most the original rank
of C. The second projection just reads those labels from U restricted to C. -/
private theorem nested_rank_le (C B : Set ι) :
    finrank (ZMod 2) (project (project U B) {i : B | i.val ∉ C}ᶜ) ≤
      finrank (ZMod 2) (project U C) := by
  let S : Set B := {i : B | i.val ∉ C}
  let g : ↥(Sᶜ) → C := fun i => ⟨i.val.val, not_not.mp i.property⟩
  have he : project (project U B) Sᶜ = copies (project U C) g := by
    unfold project copies
    rw [← Submodule.map_comp, ← Submodule.map_comp]
    rfl
  change finrank (ZMod 2) (project (project U B) Sᶜ) ≤ _
  rw [he]
  exact Submodule.finrank_map_le _ _

theorem minorRankBound : MinorRankBound := by
  classical
  intro ι _ U C D h
  have hs : C ⊆ Dᶜ := Set.disjoint_left.mp h
  let S : Set ↥(Dᶜ) := {i : ↥(Dᶜ) | i.val ∉ C}
  let f : ↥(Dᶜ \ C) → S := fun i => ⟨⟨i.val, i.2.1⟩, i.2.2⟩
  have hf : Surjective f := fun i => ⟨⟨i.val.val, i.val.property, i.property⟩, rfl⟩
  rw [Flag.grade_eq_section_project U hs, regularDistance_copies hf]
  have hd := regularDistance_le_project_add_rank U Dᶜ
  rw [compl_compl] at hd
  exact hd.trans (Nat.add_le_add_right
    ((regularDistance_le_sectionSpace_add_rank (project U Dᶜ) S).trans
      (Nat.add_le_add_left (nested_rank_le U C Dᶜ) _)) _)

theorem fullActiveGapRank : FullActiveGapRank := by
  classical
  intro ι _ r U A x t hl hlen hx ha hp
  have h : Active A x t := ⟨by rwa [hl.2], ha, hp⟩
  have hr := sigma_eq_zero_iff.mp (Nat.lt_one_iff.mp ((h.sigma_gap hl).trans_le hlen))
  have hd : Disjoint (support x) (support (cocycle A t)) :=
    Set.disjoint_left.mpr fun i hi hn => hn (ha i hi)
  have hb := minorRankBound U _ _ hd
  rw [hr.zero, zero_add] at hb
  exact ⟨hr, hb⟩

theorem activeGapRank : ActiveGapRank :=
  fun U A x t hl hlen => fullActiveGapRank U A x t hl
    ((fullLength_le_maxLength A).trans hlen)

theorem capThreeActiveGap : CapThreeActiveGap := by
  intro ι _ r L A x t hc hp hi
  have hl : Lifts A (Binary.rowSpace A) := ⟨hi, rfl⟩
  have hs : Lifts A (Saturation.modTwo L) := by
    rw [← hp.2, hl.modTwo_eq]
    exact hl
  exact activeGapRank _ A x t hs ((hs.maxLength_le_log hp hc).trans (by decide))

end GroupOptimization.GeneralDeltaIP
