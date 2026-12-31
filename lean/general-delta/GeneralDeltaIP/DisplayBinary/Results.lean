import GeneralDeltaChallenges.DisplaySegment
import GeneralDeltaIP.RegularShoreCode.Results
import GeneralDeltaIP.Replication.Spectrum
import GeneralDeltaIP.Cap.Descent
import GeneralDeltaIP.TraceLocal.Relabel

/-! # Binary presentations and invariants on enumerated shores -/

namespace GroupOptimization.GeneralDeltaIP.DisplayTree

open Binary Saturation Cap Replication
open GroupSFM GroupSFM.Machine BinaryCode
open scoped Classical

private theorem scoreCopies {X Y : Type} [Fintype X] [Fintype Y] (e : X ≃ Y)
    (L : Submodule ℚ (Y → ℚ)) (W : Submodule (ZMod 2) (Y → ZMod 2)) :
    score (copies L e) (copies W e) = score L W ∧
    (exactSide (copies L e) (copies W e) ↔ exactSide L W) := by
  unfold score exactSide
  rw [rho_copies e.surjective, modTwo_copies e.surjective, codimSum_equiv e]
  refine ⟨rfl,and_congr_right fun _ ↦ ⟨fun he ↦ ?_,fun he ↦ by rw [he]⟩⟩
  have hr : Function.RightInverse e.symm e := e.apply_symm_apply
  rw [← copies_leftInverse (modTwo L) hr, he, copies_leftInverse W hr]

theorem segmentScore : SegmentScore := by
  intro n L W X p
  exact scoreCopies (X.orderIsoOfFin rfl).toEquiv (slice L (↑X) p) (slice W (↑X) p)

theorem segmentCap {n : ℕ} (L : Rational n) (X : Finset (Fin n)) (p : Bool) :
    rho (segment L X p) ≤ rho L := by
  rw [segment, rho_copies (X.orderIsoOfFin rfl).surjective]
  cases p
  · exact rho_project_le L (↑X)
  · exact rho_section_le L (↑X)

theorem segmentRegular {n : ℕ} {W : Space n} (X : Finset (Fin n)) (p : Bool)
    (reg : Regular W) : Regular (segment W X p) := by
  apply Replication.regular
  cases p
  · exact reg.project (↑X)
  · exact reg.sectionSpace (↑X)

private theorem readPad {n : ℕ} (S : Set (Fin n)) (Y : Submodule (ZMod 2) (S → ZMod 2)) :
    project (cutSum S Y ⊥) S = Y := by
  ext x
  constructor
  · rintro ⟨y,hy,rfl⟩
    exact (mem_cutSum.mp hy).1
  intro hx
  obtain ⟨z,off,eq⟩ := exists_zero_extension S x
  exact mem_project.mpr ⟨z,mem_cutSum.mpr ⟨eq.symm ▸ hx,by rw [Submodule.mem_bot]; exact off⟩,eq⟩

private theorem restrictSpace {n : ℕ} (C : RecoverRegular.Mat n) (X : Finset (Fin n)) :
    space (C.submatrix id (X.orderEmbOfFin rfl)) =
      copies (project (space C) (↑X)) (X.orderIsoOfFin rfl) := by
  rw [copies,project,← Submodule.map_comp,space,space,Submodule.map_span,← Set.range_comp]
  rfl

theorem binarySegment : BinarySegment := by
  intro p Ω E n r A X arg mask
  have square := tableCode arg.snd.fst arg.snd.snd
  obtain ⟨up,down⟩ := RecoverRegular.shoreCode square mask
  let C := fun i ↦ if p then RecoverRegular.down (table (A i)) (X i)
    else RecoverRegular.up (table (A i)) (X i)
  have cCode : SP E (fun i ↦ matrix (C i)) := by
    cases p
    · exact up
    · exact down
  have spec (i) : space (C i) =
      cutSum (↑(X i) : Set (Fin (n i))) (slice (space (A i)) (↑(X i)) p) ⊥ := by
    have pair := RecoverRegular.shoreMatrices (table (A i)) (X i)
    rw [(sweep _).2] at pair
    cases p
    · exact pair.1
    · exact pair.2
  let B := fun i ↦ (C i).submatrix id ((X i).orderEmbOfFin rfl)
  have sub : SP E (fun i ↦ matrix (B i)) := by
    have ids := mask.orderedIndices (r := fun i ↦ (X i).card) fun _ ↦ rfl
    refine cCode.len.vec fun _ l j ↦ ?_
    have row := (cCode.pull l).get (i := fun i ↦ i.2) j
    refine (mask.card.pull l).vec fun _ l' k ↦ ?_
    have idx := ((ids.pull l).pull l').get (i := fun i ↦ i.2) k
    exact (row.pull l').get (i := fun i ↦ (X i.1.1).orderEmbOfFin rfl i.2) idx
  refine ⟨fun i ↦ table (B i),arg.fst.both (mask.card.both (tableCode mask.card sub)),?_⟩
  intro i
  unfold B
  rw [(sweep _).2,restrictSpace,spec,readPad]
  rfl

end GroupOptimization.GeneralDeltaIP.DisplayTree
