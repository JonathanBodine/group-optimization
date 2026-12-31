import GeneralDeltaChallenges.PathOptions
import GeneralDeltaIP.PathBlocks.Results
import GeneralDeltaIP.PathAttach.Results

/-! # Which endpoint moves within a block -/

namespace GroupOptimization.GeneralDeltaIP.PathPlacement

open Finset PathCube
open scoped Classical

variable {r n k p : ℕ} {D : Matrix (Fin r) (Fin n) (ZMod 2)}
    {X : Finset (Bits r)} {a c : Fin n → Bits r}
    {P : Plan n k p} {f : Fin r → Fin p} {A : Finset (Fin r)} {b : Bool}
    {j l : Fin n}

private theorem projection (draw : Draws D P X a c f) (same : P.same j l)
    {e : Fin p} (sub : A ⊆ Part f e) :
    keep A (a j - a l) =
      (if P.left (P.group j) = e then keep A (D.col j - D.col l) else 0) ∧
    keep A (c j - c l) =
      (if P.right (P.group j) = e then keep A (D.col j - D.col l) else 0) := by
  obtain ⟨ha,hc,he⟩ := draw.crossing j l same
  have diff : keep A (D.col j - D.col l) = keep A (c j - c l) - keep A (a j - a l) := by
    rw [← he,← keep_sub]
    congr 1
    abel
  have separate {u : Fin p} (ne : u ≠ e) : Disjoint A (Part f u) := by
    refine disjoint_left.mpr fun i hi hu ↦ ?_
    exact ne ((mem_filter.mp hu).2.symm.trans (mem_filter.mp (sub hi)).2)
  have ne := draw.distinct j same.1
  constructor
  · split
    · rename_i left
      have off := keep_disjoint (separate (fun h ↦ ne (left.trans h.symm))) hc
      rw [diff,off,zero_sub,minus]
    exact keep_disjoint (separate (by assumption)) ha
  split
  · rename_i right
    have off := keep_disjoint (separate (fun h ↦ ne (h.trans right.symm))) ha
    rw [diff,off,sub_zero]
  exact keep_disjoint (separate (by assumption)) hc

private theorem chooseSide (draw : Draws D P X a c f) (hA : A = ∅ ∨ A ∈ blocks D P) :
    ∃ b, ∀ h : (changing D P A).Nonempty,
      A ⊆ Part f (endpoint P b (P.group ((changing D P A).min' h))) := by
  rcases hA with rfl | hA
  · exact ⟨false,fun _ ↦ empty_subset _⟩
  obtain ⟨e,sub⟩ := contained draw A hA
  by_cases h : (changing D P A).Nonempty
  · let j := (changing D P A).min' h
    obtain ⟨l,same,ne⟩ := (mem_filter.mp ((changing D P A).min'_mem h)).2
    by_cases left : P.left (P.group j) = e
    · exact ⟨false,fun _ ↦ by simpa only [endpoint,Bool.false_eq_true,ite_false,left,j] using sub⟩
    by_cases right : P.right (P.group j) = e
    · exact ⟨true,fun _ ↦ by simpa only [endpoint,ite_true,right,j] using sub⟩
    obtain ⟨ha,hc⟩ := projection draw same sub
    rw [ite_eq_right left] at ha
    rw [ite_eq_right right] at hc
    apply (ne _).elim
    rw [← sub_eq_zero,← keep_sub,← (draw.crossing _ _ same).2.2]
    rw [show (c j - a j) - (c l - a l) = (c j - c l) - (a j - a l) by abel,
      keep_sub,hc,ha,sub_zero]
  exact ⟨false,fun h' ↦ (h h').elim⟩

theorem optionDifferences (draw : Draws D P X a c f) (hA : A = ∅ ∨ A ∈ blocks D P) :
    ∃ b, ∀ j l, P.same j l →
      keep A (a j) - keep A (a l) = shifts D P A b (start j) - shifts D P A b (start l) ∧
      keep A (c j) - keep A (c l) = shifts D P A b (finish j) - shifts D P A b (finish l) := by
  obtain ⟨b,hb⟩ := chooseSide draw hA
  refine ⟨b,?_⟩
  intro j l same
  have step (s : Bool) :
      (if sends D P A b s j then keep A (D.col j) else 0) -
        (if sends D P A b s l then keep A (D.col l) else 0) =
      if sends D P A b s j then keep A (D.col j - D.col l) else 0 := by
    have iff : sends D P A b s j ↔ sends D P A b s l := by
      simp only [sends,same.1,same.2.1,same.2.2]
    simp only [iff,keep_sub]
    split <;> simp
  simp only [shifts,marks,start,finish,Fin.append_left,Fin.append_right,step,← keep_sub]
  by_cases h : (changing D P A).Nonempty
  · have eq (s : Bool) : sends D P A b s j ↔
        endpoint P s (P.group j) = endpoint P b (P.group ((changing D P A).min' h)) :=
      ⟨fun ⟨_,_,he⟩ ↦ he,fun he ↦ ⟨same.1,h,he⟩⟩
    simp only [eq]
    exact projection draw same (hb h)
  have eq : keep A (D.col j - D.col l) = 0 := by
    rw [keep_sub,sub_eq_zero]
    exact by_contra fun ne ↦ h ⟨j,mem_filter.mpr ⟨mem_univ _,l,same,ne⟩⟩
  obtain ⟨e,sub⟩ : ∃ e, A ⊆ Part f e := by
    rcases hA with rfl|mem
    · exact ⟨P.left (P.group j),empty_subset _⟩
    exact contained draw A mem
  simpa [eq] using projection draw same sub

end GroupOptimization.GeneralDeltaIP.PathPlacement
