import GeneralDeltaChallenges.PathBundleCode
import GeneralDeltaIP.BinaryProduct.Results
import GroupOptimization.Minimization.BatchProgram

namespace GroupOptimization.GeneralDeltaIP.PathBundle

open Matrix GroupSFM GroupSFM.Machine PathCube BinaryCode
open scoped Classical

variable {Ω : Type} {E : Env Ω} {r n m d : Ω → ℕ}

private theorem appendCode {x : ∀ i, Bits (r i)} {y : ∀ i, Bits (d i)}
    (hx : SP E (fun i ↦ vector (x i))) (hy : SP E (fun i ↦ vector (y i))) :
    SP E (fun i ↦ vector (Fin.append (x i) (y i))) :=
  Run.concat (U := fun _ ↦ ZMod 2) (encode := fun _ z ↦ .bit (decide (z ≠ 0)))
    (x := x) (y := y) hx hy

private theorem joinCode {x : ∀ i, Fin (n i) → Bits (r i)}
    {y : ∀ i, Fin (m i) → Bits (r i)}
    (hx : SP E (fun i ↦ matrix (Matrix.of (x i))))
    (hy : SP E (fun i ↦ matrix (Matrix.of (y i)))) :
    SP E (fun i ↦ matrix (Matrix.of (Fin.append (x i) (y i)))) :=
  Run.concat (U := fun i ↦ Bits (r i)) (encode := fun _ ↦ BinaryCode.vector)
    (x := x) (y := y) hx hy

private theorem growCode {A : ∀ i, Matrix (Fin (r i)) (Fin (n i)) (ZMod 2)}
    (a : SP E (fun i ↦ matrix (A i)ᵀ)) (width : SP E (fun i ↦ .idx (d i))) :
    SP E (fun i ↦ matrix (Matrix.of fun j ↦ grow ((A i).col j) (d i))) := by
  have zero : SP E (fun i ↦ vector (0 : Bits (d i))) := by
    refine width.vec fun D _ _ ↦ ?_
    exact (Run.no D).congr fun _ ↦ by simp
  refine a.len.vec fun D l j ↦ ?_
  exact appendCode (E := D) (x := fun i ↦ (A i.1).col i.2)
    (y := fun i ↦ (0 : Bits (d i.1))) ((a.pull l).get (i := fun i ↦ i.2) j) (zero.pull l)

private theorem one_append {r d : ℕ} (x : Bits r) (j : Fin d) :
    Fin.append x (oneBit j) = grow x d + oneBit (j.natAdd r) := by
  funext i
  cases i using Fin.addCases with
  | left i =>
    have ne : i.castAdd d ≠ j.natAdd r := by
      intro eq
      have : i.val = r + j.val := congrArg Fin.val eq
      omega
    simp [grow,oneBit,ne]
  | right i => simp [grow,oneBit]

private theorem addCode {x : ∀ i, Bits (r i)} {j : ∀ i, Fin (d i)}
    (hx : SP E (fun i ↦ vector (x i))) (width : SP E (fun i ↦ .idx (d i)))
    (idx : SP E (fun i ↦ .idx (j i).val)) :
    SP E (fun i ↦ vector (grow (x i) (d i) + oneBit ((j i).natAdd (r i)))) := by
  have unit : SP E (fun i ↦ vector (oneBit (j i))) := by
    refine width.vec fun _ l k ↦ ?_
    exact (k.eqFin (idx.pull l)).iff fun _ ↦ by simp [oneBit]
  exact (appendCode hx unit).congr fun i ↦ congrArg BinaryCode.vector (one_append _ _)

theorem combineCode : CombineCode := by
  intro Ω E r n m d U Z c data
  have cols := data.fst.snd.fst
  have extra := data.snd.fst.fst
  have width := data.snd.fst.snd
  have u := transposeCode data.fst.snd.snd cols
  have z := transposeCode data.snd.snd.fst extra
  have third : SP E (fun i ↦ matrix (Matrix.of fun j ↦
      grow ((Z i).col j) (d i) + oneBit ((c i j).natAdd (r i)))) := by
    refine extra.vec fun D l j ↦ ?_
    exact addCode (E := D) (x := fun i ↦ (Z i.1).col i.2) (j := fun i ↦ c i.1 i.2)
      ((z.pull l).get (i := fun i ↦ i.2) j) (width.pull l)
      ((data.snd.snd.snd.pull l).get (i := fun i ↦ i.2) j)
  have all := joinCode (growCode u width) (joinCode (growCode z width) third)
  exact data.fst.fst.both ((cols.add (extra.add extra)).both
    (transposeCode all (data.fst.snd.snd.len.add width)))

end GroupOptimization.GeneralDeltaIP.PathBundle
