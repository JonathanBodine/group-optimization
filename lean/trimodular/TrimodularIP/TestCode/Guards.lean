import TrimodularIP.TestCode.Initial
import TrimodularIP.SearchCode.LatticeCode

/-!
# Computations in the first stage
-/

noncomputable section

namespace GroupOptimization.TrimodularIP.UnitBox.Test

open Matrix Circuits Polyhedra IP GroupConstrainedIP GroupSFM GroupSFM.Machine Finset Margin Certificates
open scoped Classical

variable {Ω : Type} {I : Ω → Test} {x : ∀ i, Fractions (I i).n}
    {y : ∀ i, Fractions ((I i).m + (I i).m)}

theorem arg : Binary (fun i ↦ (I i).src) (fun i ↦ (I i).src) := Act.arg _ rfl

theorem seed : Binary (fun i ↦ (I i).src) (fun _ ↦ Seed.seed true) :=
  (arg (I := I)).fst

theorem no : Binary (fun i ↦ (I i).src) (fun _ ↦ .bit false) :=
  Binary.map seed arg fun D _ ↦ Run.no D

theorem yes : Binary (fun i ↦ (I i).src) (fun _ ↦ .bit true) :=
  Binary.map seed arg fun D _ ↦ Run.yes D

theorem solveCode : Binary (fun i ↦ (I i).src) (fun i ↦ (I i).solve) := by
  refine Binary.map seed (arg (I := I)).snd.fst fun D h ↦ ?_
  have hm := h.snd.fst.len
  refine FaceLP.solveCode (J := fun _ ↦ ∅) (b := fun _ ↦ 0) h ?_ ?_
  · exact hm.empty
  refine hm.vector fun D _ _ ↦ ?_
  exact (Run.zeroQ D).congr fun i ↦ by simp

theorem priceCode (hx : Binary (fun i ↦ (I i).src) (fun i ↦ .fractions (x i)))
    (hy : Binary (fun i ↦ (I i).src) (fun i ↦ .fractions (y i))) :
    Binary (fun i ↦ (I i).src) (fun i ↦
      .fractions (FaceLP.prices (I i).X (x i).val (y i))) :=
  Binary.map seed ((arg (I := I)).snd.fst.pair (hx.pair hy)) fun _ h ↦
    FaceLP.pricesCode h.fst h.snd.fst.fractionValues h.snd.snd

theorem integralCode (hx : Binary (fun i ↦ (I i).src) (fun i ↦ .fractions (x i))) :
    Binary (fun i ↦ (I i).src) (fun i ↦ .bit (decide (IntegralPoint (liftQ (x i).val)))) :=
  Binary.map seed (hx.pair (Chart.shiftBinary seed hx)) fun _ h ↦
    Chart.integralCode h.fst.fractionValues h.snd

theorem gapCode (hx : Binary (fun i ↦ (I i).src) (fun i ↦ .fractions (x i))) :
    Binary (fun i ↦ (I i).src) (fun i ↦
      .bit (decide (0 ≤ gap (I i).w (I i).t (liftQ (x i).val)))) := by
  refine Binary.map seed ((arg (I := I)).snd.pair hx) fun D h ↦ ?_
  have hv := h.fst.fst.snd.snd.snd.dot h.snd.fractionValues
  refine (h.fst.snd.fst.leQ hv).iff fun i ↦ ?_
  rw [gap,sub_nonneg]
  simp [liftQ,dotProduct,realVec,← Rat.cast_le (K := ℝ)]

end GroupOptimization.TrimodularIP.UnitBox.Test
