import GeneralDeltaIP.Paper6.ArityNamesCode

/-! # Writing all four blocks of the integral host -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Paper.S6.Arity.Local

open Finset Matrix Module Binary Function Block
open Polyhedra Schur PortMinor PortSign Clique Relations
open scoped Classical

variable {h m n : ℕ} {B : Input h m n}

open GroupSFM GroupSFM.Machine GroupConstrainedIP Certificates
open TrimodularIP.Program TrimodularIP.Margin
open Number
open PathTest (points graph)

namespace Program

variable {Ω : Type} {E : Env Ω} {src : Ω → Value} {h n m v : Ω → ℕ}
  {B : ∀ i, Input (h i) (m i) (n i)}

def H {h m n : ℕ} (B : Input h m n) := B.matrix (names m n)

section
variable {h n m : ℕ} (B : Input h m n)

theorem leftUpper (i : Fin h) (j : Fin n) :
    H B (i.castAdd m) (j.castAdd (links m)) = B.privateRows i j := by
  simp [H,Input.matrix,Input.board,Number.first,Input.physical]

theorem leftLower (i : Fin m) (j : Fin n) :
    H B (Fin.natAdd h i) (j.castAdd (links m)) = B.exportRows i j := by
  simp [H,Input.matrix,Input.board,Number.first,Input.physical]

theorem rightUpper (i : Fin h) (j : Fin (links m)) :
    H B (i.castAdd m) (Fin.natAdd n j) = 0 := by
  simp [H,Input.matrix,Input.board,Number.last,Input.anchor]

theorem rightLower (i : Fin m) (j : Fin (links m)) :
    H B (Fin.natAdd h i) (Fin.natAdd n j) =
      (if i.castSucc = Number.tail m j then 1 else 0) -
      (if i.castSucc = Number.head m j then 1 else 0) := by
  simp [H,Input.matrix,Input.board,Number.last,Input.anchor,incidence,root,unit,
    Number.tail,Number.head]
  rfl

end

theorem boardCode (arg : SP E (fun i ↦ (B i).data)) :
    SP E (fun i ↦ .integerMatrix (H (B i))) := by
  have left := arg.fst.snd.snd
  have right := arg.snd
  have md := right.len
  have span := (pairsCode md).card
  apply join (m := h) (n := m) (a := fun i u ↦ .integerVector (H (B i) u))
  · refine left.len.vec fun _ q u ↦ ?_
    let a := fun (i : Steps h) j ↦
      Value.rat (H (B i.1) (i.2.castAdd (m i.1)) j : ℚ)
    refine join (m := fun i : Steps h ↦ n i.1) (n := fun i : Steps h ↦ links (m i.1)) (a := a) ?_ ?_
    · refine ((left.pull q).get (i := fun i ↦ i.2) u).congr fun i ↦ ?_
      simp [Value.integerVector,Value.rats,a,leftUpper]
    refine (span.pull q).vec fun F _ _ ↦ ?_
    exact (Run.zeroQ F).congr fun i ↦ by simp [a,rightUpper]
  refine md.vec fun _ q u ↦ ?_
  let a := fun (i : Steps m) j ↦
    Value.rat (H (B i.1) (Fin.natAdd (h i.1) i.2) j : ℚ)
  refine join (m := fun i : Steps m ↦ n i.1) (n := fun i : Steps m ↦ links (m i.1)) (a := a) ?_ ?_
  · refine ((right.pull q).get (i := fun i ↦ i.2) u).congr fun i ↦ ?_
    simp [Value.integerVector,Value.rats,a,leftLower]
  refine (span.pull q).vec fun F l j ↦ ?_
  obtain ⟨t,r⟩ := endsCode (j := fun i ↦ i.2) ((md.pull q).pull l) j
  have row : SP F (fun i ↦ .idx i.1.2.castSucc.val) := u.pull l
  have x := ((row.eqFin t).ite (Run.oneQ F) (Run.zeroQ F)).congr
    fun _ ↦ (apply_ite Value.rat _ (1:ℚ) 0).symm
  have y := ((row.eqFin r).ite (Run.oneQ F) (Run.zeroQ F)).congr
    fun _ ↦ (apply_ite Value.rat _ (1:ℚ) 0).symm
  exact (x.subQ y).congr fun i ↦ by simp [a,rightLower]

end Program

end GroupOptimization.GeneralDeltaIP.Paper.S6.Arity.Local
