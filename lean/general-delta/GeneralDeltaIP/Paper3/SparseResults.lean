import GeneralDeltaIP.Paper3.SparseCorners

/-!
# Lemma 3.17 — the two separated-reading bounds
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


theorem separatedReadings : SeparatedReadings := by
  intro p b c hp _
  let m := (2*b+1)*p
  obtain ⟨h,k,enough,limit⟩ := interior m c (by unfold m; positivity)
  let t := h + 2 * (threshold k + 5)
  let L := room h t
  let B := 3*k + (c+1)*(3*k) + threshold k + 4
  have pos : 1 ≤ L := by
    obtain ⟨size,_,_,fit⟩ := scale_bounds h t
    exact (by omega : 1 ≤ scale h).trans fit
  refine ⟨L,B,pos,by unfold B; omega,?_⟩
  intro K I _ _ n A s even X palette excluded
  obtain ⟨C,cost,pal⟩ := palette
  obtain ⟨Y,close,no⟩ := excluded
  have safeX : Safe X C m := ⟨pal,fun hit ↦ no (near close hit)⟩
  have safe : Safe (system left right A.row) C m := safeX.below
    (sMinor.symm (Sum.elim s (fun _ ↦ false)) _)
  by_cases size : L ≤ n
  · constructor
    · intro S sep inner
      have mob : Switch.Mobile left right S h := mobile (S := S) (h := h) (t := t) (by unfold t; omega) le_rfl size sep inner
      have small := sparsify limit (A := A.row) even safe cost mob
      obtain ⟨D,rank,wt⟩ := repair (M := A) small
      refine ⟨⟨D,rank.trans (by unfold B; omega),wt⟩,?_⟩
      intro char
      obtain ⟨Z,sub,num,light⟩ := clear (M := A) even safe.palette mob (by omega) small
      have bound := num.trans (Nat.mul_le_mul_right _ (show C.card+1 ≤ c+1 by omega))
      exact ⟨Z,sub,bound.trans (by unfold B; omega),light⟩
    intro S T dis sep inner
    obtain ⟨D,rank,choice⟩ := separateGrid (A := A.row) limit (t := t) le_rfl size
      (by unfold t; omega) even safe cost dis sep inner
    exact ⟨D,rank.trans (by unfold B; omega),choice⟩
  have empty (S : Set (Vertex n)) (inner : ∀ v ∈ S, deep L v) : S = ∅ := by
    apply Set.eq_empty_of_forall_notMem
    intro v hv
    have := inner _ hv
    unfold deep at this
    omega
  constructor
  · intro S _ inner
    rw [empty S inner]
    refine ⟨⟨0,by simp,?_⟩,fun _ ↦ ⟨∅,Set.Subset.rfl,by simp,?_⟩⟩
    · intro i
      exact Set.ncard_le_one_iff_subsingleton.mpr (fun x _ ↦ x.property.elim)
    intro i
    simp
  intro S T _ _ inner
  rw [empty S inner]
  exact ⟨0,by simp,fun _ ↦ .inl (by simp)⟩

end Sparse

end GroupOptimization.GeneralDeltaIP.Paper.S3
