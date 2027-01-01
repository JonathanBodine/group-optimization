import GeneralDeltaIP.AstraApprox.Choose
import GeneralDeltaIP.AstraApprox.Single

/-! # Theorem B. The same program handles all pairs at all levels. -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Astra.Approx.Cuts

open Matrix IP GroupConstrainedIP GroupSFM GroupSFM.Machine
open scoped Classical

open Finset Module Function Binary Saturation DisplayTree Shore
open Terminals (Frame)
open TrimodularIP.Margin TrimodularIP.Program GroupConstrainedIP.Certificates
open RecoverRegular (capSource)
open BinaryCode
open private buildCode from GeneralDeltaIP.DisplaySingle.Results

def outcome {n : ℕ} (L : Rational n) (W : Space n) (y : Value) :=
  (∃ v, Hub.finalFrame L (defect L W) v ∧ y = .pair (.bit false) v) ∨
  ∃ (X : Finset (Fin n)) (p q : Bool), Sharp L W X p q ∧
    y = .pair (.bit true) (.pair (.mask X) (.pair (.bit p) (.bit q)))

variable {Ω : Type} {src : Ω → Value} {n r a : Ω → ℕ}
    {H : ∀ i, Matrix (Fin (r i)) (Fin (n i)) ℤ}
    {A : ∀ i, Matrix (Fin (a i)) (Fin (n i)) (ZMod 2)}

private theorem pack {W : ∀ i, Space (n i)} {b k m : Ω → ℕ}
    {M : ∀ i, Matrix (Fin (m i)) (Fin (n i)) ℤ}
    {S : ∀ i, SignedTree (n i) (b i) (k i)} {home : ∀ i, Fin (n i) → Fin (b i)}
    {y : Ω → Value} (arg : Binary src (fun i ↦ capSource (H i)))
    (mat : Binary src (fun i ↦ .integerMatrix (M i)))
    (tree : Binary src (fun i ↦ (S i).encode))
    (model : ∀ i, Model (M i) (S i)) (own : ∀ i, Packing.Owns (S i) (home i))
    (span : ∀ i, Binary.rowSpace (M i) = W i)
    (pos : ∀ i, 0 < defect (Cap.rowSpace (H i)) (W i))
    (out : Binary src y)
    (ok : ∀ i, step (Cap.rowSpace (H i)) (W i) (S i) (home i) (y i)) :
    Procedure src (fun i ↦ outcome (Cap.rowSpace (H i)) (W i)) := by
  have shape (i) : ∃ flag z, y i = .pair (.bit flag) z ∧
      (flag = true → outcome (Cap.rowSpace (H i)) (W i) (y i)) ∧
      (flag ≠ true → ∃ u, DisplayTree.ready (Cap.rowSpace (H i)) (Binary.rowSpace (M i))
        (S i) (home i) u ∧ z = .idx u.val) := by
    rcases ok i with ⟨u,ready,eq⟩ | ⟨X,p,q,h,eq⟩
    · exact ⟨false,_,eq,by simp,fun _ ↦ ⟨u,by rw [span]; exact ready,rfl⟩⟩
    exact ⟨true,_,eq,fun _ ↦ .inr ⟨X,p,q,h,eq⟩,by simp⟩
  choose flag z eq yes no using shape
  have data := out.congr eq
  refine Procedure.branch (C := fun i ↦ flag i = true) (data.fst.congr fun _ ↦ by simp) ?_ ?_
  · exact (out.pull Subtype.val).result fun i ↦ yes i.val i.property
  let I := {i // flag i ≠ true}
  choose u ready key using fun i : I ↦ no i.val i.property
  have run := Hub.center (Ω := I) (H := fun i ↦ H i.val) (A := fun i ↦ M i.val)
    (B := fun i ↦ S i.val) (home := fun i ↦ home i.val) (u := u)
    (arg.pull Subtype.val) (mat.pull Subtype.val) (tree.pull Subtype.val)
    ((data.snd.pull Subtype.val).congr key) (fun i ↦ model i.val) (fun i ↦ own i.val)
    ready (fun i ↦ by rw [span]; exact pos i.val)
  obtain ⟨v,code,done⟩ := Procedure.iff_binary.mp run
  have bit : Binary src (fun _ ↦ .bit false) := Act.bool arg.fst.fst false
  refine ((bit.pull Subtype.val).pair code).result fun i ↦ .inl ⟨v i,?_,rfl⟩
  rw [← span]
  exact done i

theorem positive (arg : Binary src (fun i ↦ capSource (H i)))
    (bin : Binary src (fun i ↦ SignTable.source (A i)))
    (reg : ∀ i, Regular (space (A i))) (pos : ∀ i, 0 < n i)
    (good : ∀ i, 0 < defect (Cap.rowSpace (H i)) (space (A i))) :
    Procedure src (fun i ↦ outcome (Cap.rowSpace (H i)) (space (A i))) := by
  let M := fun i ↦ SignTable.witness (A i)
  have mat : Binary src (fun i ↦ .integerMatrix (M i)) :=
    (SignTable.answerCode (A := A) bin).snd
  have valid := fun i ↦ (SignTable.witness_ok (A i)).mp (reg i)
  have tu := fun i ↦ (valid i).1
  have span := fun i ↦ (valid i).2.2
  obtain ⟨b,k,S,tree,model⟩ := buildCode (M := M)
    (arg.fst.pair (arg.snd.fst.pair mat)) pos tu
  choose home own using fun i ↦ Packing.exists_home (model i).1
  have flags := tableFlags (H := H) (A := A) (S := S) (home := home)
    (bitData_iff.mpr arg) (bitData_iff.mpr bin) (bitData_iff.mpr tree) own
  have run : Computes (binaryEnv src) (fun i ↦
      step (Cap.rowSpace (H i)) (space (A i)) (S i) (home i)) := by
    refine Gain.Reading.Core.chooseAct arg.fst
      ((arg.snd.fst.pair tree).pair (bitData_iff.mp flags)) fun _ data ↦ ?_
    refine pivot (L := fun i ↦ Cap.rowSpace (H i)) (W := fun i ↦ space (A i))
      (S := S) (home := home) data.fst.fst data.fst.snd data.snd own fun i j ↦ ?_
    rw [← span]
    exact DisplayTree.width (model i) (own i) j
  obtain ⟨y,out,ok⟩ := run
  exact pack (H := H) (M := M) (S := S) (home := home) (W := fun i ↦ space (A i))
    arg mat tree model own span good out ok

theorem process (arg : Binary src (fun i ↦ capSource (H i)))
    (bin : Binary src (fun i ↦ SignTable.source (A i)))
    (reg : ∀ i, Regular (space (A i))) (pos : ∀ i, 0 < n i) :
    Procedure src (fun i ↦ outcome (Cap.rowSpace (H i)) (space (A i))) := by
  let C i := Cap.rho (Cap.rowSpace (H i)) = 1
  refine Procedure.branch (C := C) (isOne (A := H) arg) ?_ ?_
  · have run := Hub.noCost (Ω := {i // C i}) (H := fun i ↦ H i.val)
      (g := fun i ↦ defect (Cap.rowSpace (H i.val)) (space (A i.val)))
      (arg.pull Subtype.val) (fun i ↦ pos i.val) Subtype.property
    obtain ⟨v,code,done⟩ := Procedure.iff_binary.mp run
    have bit : Binary src (fun _ ↦ .bit false) := Act.bool arg.fst.fst false
    exact ((bit.pull Subtype.val).pair code).result fun i ↦ .inl ⟨v i,done i,rfl⟩
  exact positive (Ω := {i // ¬ C i}) (H := fun i ↦ H i.val) (A := fun i ↦ A i.val)
    (arg.pull Subtype.val) (bin.pull Subtype.val) (fun i ↦ reg i.val) (fun i ↦ pos i.val)
    (fun i ↦ Nat.pos_of_ne_zero fun h ↦ i.property ((zeroIff _ _).mp h).1)

end GroupOptimization.GeneralDeltaIP.Astra.Approx.Cuts
