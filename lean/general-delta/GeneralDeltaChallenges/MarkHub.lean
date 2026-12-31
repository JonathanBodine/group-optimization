import GeneralDeltaChallenges.MarkInside

/-! # Choosing pieces whose local arms use a common hub -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Mark

open Finset Matrix Module Binary Function Block Wing
open scoped Classical

variable {ι C V : Type}

structure Hub (G : Ends ι V) (e : C → Fin 3 → ι) (a : C → Fin 3 → V)
    (Y : Set ι) (A : Finset C) (L : C → Set ι) (W : Set V)
    (y : C → Fin 3 → V) (P : C → Fin 3 → Set V) : Prop where
  small : W.Subsingleton
  old : W ⊆ border G Y
  arms : ∀ c ∈ A, Pieces G Y (L c) (e c) (a c) (y c) (P c)
  ends : ∀ c ∈ A, Set.range (y c) = exits G Y (L c) ∪ W
  apart : ∀ c ∈ A, ∀ b ∈ A, ∀ i j, (c, i) ≠ (b, j) → P c i ∩ P b j ⊆ W

def ChooseHub : Prop :=
  ∀ {ι C V : Type} [Fintype ι] [Fintype C] [Fintype V]
    (G : Ends ι V) (cog : Bool) (e : C → Fin 3 → ι) (a : C → Fin 3 → V)
    (s d : ℕ) (Y : Set ι) (F T : Finset C) (L : C → Set ι), 3 ≤ s →
    2 * (allowance s + s) ≤ Fintype.card C → Network G cog e a →
    Pool G e s d Y F L → Exits G s d Y T L → T ⊆ F →
    ∃ A ⊆ T, A.card = s ∧ ∃ W y P, Hub G e a Y A L W y P

end GroupOptimization.GeneralDeltaIP.Mark
