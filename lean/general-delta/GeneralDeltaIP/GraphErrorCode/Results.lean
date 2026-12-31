import GeneralDeltaChallenges.RecoverGraph
import GeneralDeltaIP.BinaryAlgebra.Results
import GeneralDeltaIP.Cost.Basic
import GroupOptimization.Minimization.BatchProgram

/-! # Computing the sum of codimensions from three binary ranks -/

namespace GroupOptimization.GeneralDeltaIP.RecoverGraph

open Matrix Module BinaryCode GroupSFM GroupSFM.Machine

variable {r m n : ℕ}

private def combined (A : Matrix (Fin r) (Fin n) (ZMod 2))
    (B : Matrix (Fin m) (Fin n) (ZMod 2)) :=
  Matrix.of (Fin.append A.row B.row)

private theorem combined_space (A : Matrix (Fin r) (Fin n) (ZMod 2))
    (B : Matrix (Fin m) (Fin n) (ZMod 2)) :
    space (combined A B) = space A ⊔ space B := by
  have eq : Set.range (combined A B).row = Set.range A.row ∪ Set.range B.row := by
    change Set.range (Fin.append A.row B.row) = _
    ext x
    constructor
    · rintro ⟨j,rfl⟩
      cases j using Fin.addCases with
      | left j => exact Or.inl ⟨j,(Fin.append_left ..).symm⟩
      | right j => exact Or.inr ⟨j,(Fin.append_right ..).symm⟩
    rintro (⟨j,rfl⟩|⟨j,rfl⟩)
    · exact ⟨j.castAdd m,Fin.append_left ..⟩
    exact ⟨j.natAdd r,Fin.append_right ..⟩
  rw [space, eq, Submodule.span_union]
  rfl

private theorem formula (A : Matrix (Fin r) (Fin n) (ZMod 2))
    (B : Matrix (Fin m) (Fin n) (ZMod 2)) :
    (combined A B).rank + (combined A B).rank - (A.rank + B.rank) =
      Binary.codimSum (space A) (space B) := by
  have rank_eq {k : ℕ} (M : Matrix (Fin k) (Fin n) (ZMod 2)) :
      M.rank = finrank (ZMod 2) (space M) := rank_eq_finrank_span_row M
  rw [rank_eq, combined_space, rank_eq A, rank_eq B]
  have := Binary.codimSum_add_twice_finrank_inf (space A) (space B)
  have := Submodule.finrank_sup_add_finrank_inf_eq (space A) (space B)
  omega

theorem errorCode : ErrorCode := by
  intro Ω E r n m A B cols a b
  have both : SP E (fun i ↦ matrix (combined (A i) (B i))) :=
    Run.concat (U := fun i ↦ Fin (n i) → ZMod 2) (encode := fun _ ↦ BinaryCode.vector)
      (x := fun i ↦ (A i).row) (y := fun i ↦ (B i).row) a b
  have top := (basisCode cols both).1
  have sum := (basisCode cols a).1.add (basisCode cols b).1
  exact ((top.add top).sub sum).congr fun i ↦ congrArg Value.idx (formula (A i) (B i))

end GroupOptimization.GeneralDeltaIP.RecoverGraph
