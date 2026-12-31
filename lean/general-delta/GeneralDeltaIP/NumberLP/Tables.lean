import GeneralDeltaChallenges.Numbering
import GroupOptimization.Graphic.GridProgram

/-! # Concatenating and flattening numbered tables

The order on a product agrees with the row-major order of the grid routine.
For a sum, all left entries precede the right entries.
-/

namespace GroupOptimization.GeneralDeltaIP.Stable.NumberLP

open GroupSFM.Machine

variable {Ω : Type} {E : Env Ω} {I J : Ω → Type}
  (L : ∀ i, Numbering (I i)) (R : ∀ i, Numbering (J i))

theorem sumTable (f : ∀ i, I i ⊕ J i → Value)
    (left : SP E (fun i ↦ (L i).table fun u ↦ f i (.inl u)))
    (right : SP E (fun i ↦ (R i).table fun u ↦ f i (.inr u))) :
    SP E (fun i ↦ ((L i).sum (R i)).table (f i)) := by
  refine (left.appendArray right).congr fun i ↦ congrArg (Value.vec _) ?_
  funext k
  have eqn (a : Fin (L i).n ⊕ Fin (R i).n) :=
    congrArg (fun t ↦ f i (Equiv.sumCongr (L i).e (R i).e t))
      (finSumFinEquiv.symm_apply_apply a).symm
  induction k using Fin.addCases with
  | left j =>
    rw [Fin.append_left]
    exact eqn (.inl j)
  | right j =>
    rw [Fin.append_right]
    exact eqn (.inr j)

theorem prodTable (f : ∀ i, I i × J i → Value)
    (size : SP E (fun i ↦ .idx (R i).n))
    (grid : SP E (fun i ↦ (L i).table fun u ↦ (R i).table fun v ↦ f i (u,v))) :
    SP E (fun i ↦ ((L i).prod (R i)).table (f i)) :=
  grid.gridBlock size

end GroupOptimization.GeneralDeltaIP.Stable.NumberLP
