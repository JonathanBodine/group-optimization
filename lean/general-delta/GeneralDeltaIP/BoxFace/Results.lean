import GeneralDeltaChallenges.BoxRead
import GeneralDeltaIP.GridDual.Results

/-! # Reading a translated face grid from the dual grid space -/

namespace GroupOptimization.GeneralDeltaIP.BoxGrid

open Binary Grid Relations Function

variable {m n : ℕ}

private theorem place_injective (B : Box n (m+1)) : Injective B.place := by
  intro v w eq
  obtain ⟨h,k⟩ := Prod.mk.inj eq
  have r : B.row + v.1.val = B.row + w.1.val := congrArg (@Fin.val n) h
  have c : B.col + v.2.val = B.col + w.2.val := congrArg (@Fin.val n) k
  exact Prod.ext (Fin.ext (Nat.add_left_cancel r)) (Fin.ext (Nat.add_left_cancel c))

private theorem cross_value (B : Box (n+1) (m+1)) (x : Bits (Faces.Face (n+1))) (e : Edge m) :
    Faces.cycle (n+1) x (B.cross e) = difference m (x ∘ B.place) e := by
  rcases e with ⟨i,j⟩|⟨i,j⟩
  · let k : Fin n := ⟨B.row + i.val,by have := B.fitRow; omega⟩
    exact Faces.value x (.inl (k,B.colMap j))
  let k : Fin n := ⟨B.col + j.val,by have := B.fitCol; omega⟩
  exact Faces.value x (.inr (B.rowMap i,k))

theorem faceGrid : FaceGrid := by
  intro n m B
  cases n with
  | zero => have := B.fitRow; omega
  | succ n =>
    rw [← Faces.basis]
    ext y
    constructor
    · rintro ⟨_,⟨x,rfl⟩,rfl⟩
      exact ⟨x ∘ B.place,funext fun e ↦ (cross_value B x e).symm⟩
    rintro ⟨x,rfl⟩
    let z := extend B.place x 0
    have eq : z ∘ B.place = x := funext fun v ↦ (place_injective B).extend_apply x 0 v
    refine ⟨_,⟨z,rfl⟩,funext fun e ↦ ?_⟩
    change Faces.cycle (n+1) z (B.cross e) = difference m x e
    rw [cross_value,eq]

end GroupOptimization.GeneralDeltaIP.BoxGrid
