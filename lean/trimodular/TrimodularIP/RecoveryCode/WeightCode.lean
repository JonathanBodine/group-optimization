import TrimodularIP.RecoveryCode.Weights

/-! # Greedy rows, signed objective and clearing the basis determinant -/

noncomputable section

namespace GroupOptimization.TrimodularIP.UnitBox.Recovery

open Matrix Finset Circuits Polyhedra IP GroupConstrainedIP Certificates GroupSFM GroupSFM.Machine
open Short Program Margin
open scoped Classical

variable {Ω : Type} {E : Env Ω} {m n : Ω → ℕ} {X Y : ∀ i, UnitBox (Fin (m i)) (n i)}
  {x y w c : ∀ i, Vec ℤ (n i)} {a b t : Ω → ℤ} {k T : Ω → ℕ} {src : Ω → Value}

theorem orderCode (h : ∀ i, (X i).Admissible)
    (ha : SP E (fun i ↦ .integerMatrix (X i).Q)) :
    SP E (fun i ↦ .indices fun j ↦ (order (h i) j).val) := by
  have hq : SP E (fun i ↦ .mat (overQ (X i).Q)) := ha
  exact hq.greedyOrder hq.len.empty (fun i ↦ rank (h i))

theorem basisCode (h : ∀ i, (X i).Admissible)
    (ha : SP E (fun i ↦ .integerMatrix (X i).Q)) :
    SP E (fun i ↦ .mat (overQ (basis (h i)))) := by
  have hq : SP E (fun i ↦ .mat (overQ (X i).Q)) := ha
  exact hq.pickRows (orderCode h ha)

theorem offsetCode (h : ∀ i, (X i).Admissible)
    (arg : SP E (fun i ↦ (X i).encoded (w i))) :
    SP E (fun i ↦ .integerVector (offset (h i))) := by
  have hf := orderCode h arg.fst
  exact hf.len.vector fun _ l hj ↦ (arg.snd.fst.pull l).entry ((hf.pull l).indexAt hj)

theorem determinantCode (h : ∀ i, (X i).Admissible)
    (ha : SP E (fun i ↦ .integerMatrix (X i).Q)) :
    SP E (fun i ↦ .rat (basis (h i)).det) :=
  (basisCode h ha).determinant.congr fun _ ↦ congrArg Value.rat Lattice.Inverse.detCast.symm

theorem rowProduct {B : ∀ i, Mat ℤ (n i) (n i)}
    (hb : SP E (fun i ↦ .mat (overQ (B i))))
    (hw : SP E (fun i ↦ .integerVector (w i))) :
    SP E (fun i ↦ .integerVector (w i ᵥ* B i)) := by
  have hw' : SP E (fun i ↦ .rats (intVec ℚ (w i))) := hw
  refine hw.len.vector fun D t hj ↦ ?_
  exact ((hw'.pull t).dot ((hb.pull t).matrixColumn hj)).congr fun i ↦ by
    simp [vecMul,dotProduct,overQ,intVec]

theorem pricesCode (h : ∀ i, (X i).Admissible)
    (arg : SP E (fun i ↦ (X i).encoded (w i))) :
    SP E (fun i ↦ .integerVector (prices (h i) (w i))) := by
  have hb := basisCode h arg.fst
  have hadj := hb.adjugateZ (fun _ ↦ block_det _)
  have hw := rowProduct (w := w) hadj arg.snd.snd.snd
  have hd := determinantCode h arg.fst
  refine hw.len.vector fun D t hj ↦ ?_
  exact ((hd.pull t).mulQ ((hw.pull t).entry hj)).congr fun i ↦ by simp [prices]

end GroupOptimization.TrimodularIP.UnitBox.Recovery
