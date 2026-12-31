import GeneralDeltaChallenges.BrickWall

/-! # An ordered pair of wall vertices determines at most one link -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Brick

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Replication Block

variable {E I J V C : Type} {U : Space E} {X Y S : Set E} {m n k d w : ℕ}
    {p : I → Set E} {b : Fin m × Fin n → Set E}

open Subdivision Tracks Wall

variable {r : ℕ}

theorem unique : Unique := by
  rintro r ⟨e,_⟩ ⟨f,_⟩ left right
  apply Subtype.ext
  have l : Interior.left e = Interior.left f := congrArg Subtype.val left
  have h : Interior.right e = Interior.right f := congrArg Subtype.val right
  change e = f
  rcases e with ⟨i,j⟩|⟨i,j⟩ <;> rcases f with ⟨a,b⟩|⟨a,b⟩ <;>
    simp only [Interior.left,Interior.right,Sum.elim_inl,Sum.elim_inr,Prod.mk.injEq,
      Sum.inl.injEq,Sum.inr.injEq,Fin.ext_iff,Fin.val_castSucc,Fin.val_succ] at l h ⊢ <;>
    omega

end GroupOptimization.GeneralDeltaIP.Brick
