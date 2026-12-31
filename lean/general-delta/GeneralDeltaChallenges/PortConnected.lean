import GeneralDeltaChallenges.PortMatch

/-! # Connectivity of the private chart -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.PortSign

open Finset Matrix Module Function
open Binary
open scoped Classical

variable {ι : Type} [Fintype ι] {K H R : Submodule ℚ (ι → ℚ)} {X : Set ι}

/-- A column basis whose private chart has no separating vertex partition. -/
def spans {p : ℕ} (T : Matrix (Fin p) ι ℤ) (J : Fin p → ι) :=
  ∀ S : Set ι, (∀ i j, T i j ≠ 0 → (J i ∈ S ↔ j ∈ S)) → S = ∅ ∨ S = Set.univ

def ChartLinked : Prop :=
  ∀ {ι : Type} [Fintype ι] {p : ℕ} (T : Matrix (Fin p) ι ℤ) (J : Fin p → ι),
    T.submatrix id J = 1 → (linked (dual (Cap.rowSpace T)) ↔ spans T J)

def LinkSigns : Prop :=
  ∀ {ι : Type} [Fintype ι] {K R : Submodule ℚ (ι → ℚ)} {X : Set ι},
    Matches X K R → (linked K ↔ linked R)

end GroupOptimization.GeneralDeltaIP.PortSign
