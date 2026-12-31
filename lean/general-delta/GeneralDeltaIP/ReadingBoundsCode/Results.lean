import GeneralDeltaIP.ReadingBoundsCode.Minimum

/-! # Constructing a signed box and testing constant constraints -/

namespace GroupOptimization.GeneralDeltaIP.Gain.Reading

open Matrix GroupSFM.Machine
open Stable.WalkLP (states statesCount atKey)
open BoundsCode
open scoped Classical

variable {Ω : Type} {E : Env Ω} {N m : Ω → ℕ}
    {A : ∀ i, Matrix (Fin (N i)) (Fin (m i)) ℤ}
    {I : ∀ i, Box (N i)} {z : ∀ i, Fin (N i) → ℤ}

private theorem sumCode {u v : ∀ i, Fin (m i) → ℤ}
    (a : SP E (fun i ↦ .integerVector (u i))) (b : SP E (fun i ↦ .integerVector (v i))) :
    SP E (fun i ↦ .integerVector (u i + v i)) := by
  refine a.len.vector fun _ l j ↦ ?_
  exact (((a.pull l).entry j).addQ ((b.pull l).entry j)).congr fun _ ↦ by simp

theorem systemCode (size : SP E (fun i ↦ .idx (m i)))
    (matrix : SP E (fun i ↦ .integerMatrix (A i)))
    (pins : SP E (fun i ↦ (I i).input)) (offset : SP E (fun i ↦ .integerVector (z i))) :
    SP E (fun i ↦ Stable.Box.data (system (A i) (I i) (z i))) := by
  have cap : SP E (fun i ↦ .rat (N i : ℤ)) :=
    matrix.len.castQ.congr fun _ ↦ by simp
  have twice : SP E (fun i ↦ .rat (2 * (N i : ℤ) : ℤ)) :=
    (cap.addQ cap).congr fun _ ↦ by simp [two_mul]
  have len := statesCount size
  have upper : SP E (fun i ↦ (states (m i)).weights (system (A i) (I i) (z i)).upper) := by
    refine len.vec fun D l j ↦ ?_
    have key := atKey (E := D) (fun i ↦ states (m i.1)) j
    exact minimumCode (size.pull l) (matrix.pull l) (pins.pull l) (offset.pull l)
      (cap.pull l) (unitCode (size.pull l) key)
  have pairs : SP E (fun i ↦ (states (m i)).loads (system (A i) (I i) (z i)).bound) := by
    refine len.vec fun D l j ↦ (len.pull l).vec fun F r k ↦ ?_
    have left := unitCode (size.pull l) (atKey (E := D) (fun i ↦ states (m i.1)) j)
    have right := unitCode (size.pull (r.trans l))
      (atKey (E := F) (fun i ↦ states (m i.1.1)) k)
    have pull := r.trans l
    exact minimumCode (size.pull pull) (matrix.pull pull) (pins.pull pull) (offset.pull pull)
      (twice.pull pull) (sumCode (left.pull r) right)
  exact matrix.len.both (upper.both pairs)

theorem constantsCode (size : SP E (fun i ↦ .idx (m i)))
    (matrix : SP E (fun i ↦ .integerMatrix (A i)))
    (pins : SP E (fun i ↦ (I i).input)) (offset : SP E (fun i ↦ .integerVector (z i))) :
    SP E (fun i ↦ .bit (decide (constants (A i) (I i) (z i)))) := by
  have zero : SP E (fun i ↦ .integerVector (0 : Fin (m i) → ℤ)) :=
    size.vector fun D _ _ ↦ (Run.zeroQ D).congr fun _ ↦ by simp
  let P := fun i e ↦ row (A i) e = 0 → 0 ≤ rhs (I i) (z i) e
  let L := fun i ↦ states (N i)
  refine ((statesCount matrix.len).all (R := fun i j ↦ P i ((L i).e j)) ?_).iff fun i ↦ ?_
  · intro D l j
    have key := atKey (E := D) (fun i ↦ L i.1) j
    have same := matchesCode (size.pull l) (matrix.pull l) key (zero.pull l)
    have value := rhsCode (pins.pull l) (offset.pull l) key
    exact (same.imp ((Run.zeroQ D).leQ value)).iff fun _ ↦ by unfold P; norm_cast
  exact ⟨fun h e ↦ by simpa only [Equiv.apply_symm_apply] using h ((L i).e.symm e),
    fun h j ↦ h _⟩

end GroupOptimization.GeneralDeltaIP.Gain.Reading
