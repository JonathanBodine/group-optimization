import GeneralDeltaChallenges.Mixed
import GeneralDeltaIP.PureJoin.Results
import GeneralDeltaIP.Parallel.Results

/-! # Reassembling a regularized block with the untouched potential coordinates -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Flow

open Finset Matrix Module Cap
open scoped Classical

open Gain

variable {N h q R : ℕ} {T : Matrix (Fin h) (Fin N) ℤ} {B : Finset (Fin N)}

theorem Separable.regularized (sep : Separable T B) (Z : Finset (Fin N)) (sub : Z ⊆ B)
    (reg : Fits TUFamily (restrictCols (B \ Z) T))
    (wire : Fits (Pure q R) (restrictCols (univ \ B) T)) :
    Fits (Potential q R) (restrictCols (univ \ Z) T) := by
  let F := (univ : Finset (Fin N)) \ Z
  let A := Wiring.keep F B
  have left : F ∩ B = B \ Z := by ext; simp [F,and_comm]
  have right : F ∩ (univ \ B) = univ \ B := by
    ext i
    simp only [F,mem_inter,mem_sdiff,mem_univ,true_and]
    exact ⟨And.right,fun h ↦ ⟨fun hz ↦ h (sub hz),h⟩⟩
  have eq : univ \ A = Wiring.keep F (univ \ B) := by ext; simp [A,Wiring.mem_keep]
  apply pureJoin q R (restrictCols F T) A (sep.read (F.orderEmbOfFin rfl))
  · rw [fits_nested,show A = Wiring.keep F B from rfl,Wiring.image_keep,left]
    exact reg
  rw [eq,fits_nested,Wiring.image_keep,right]
  exact wire

end GroupOptimization.GeneralDeltaIP.Flow
