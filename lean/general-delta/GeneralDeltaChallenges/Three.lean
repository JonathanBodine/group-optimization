import GeneralDeltaChallenges.Cores

/-! # Restoring the distance bound from three-connected minors

The first connectivity step in 8714688ae8ac4533. A cut of order below
two either lowers the cap on both children or admits an exact compression.
The induction only spends a factor of two in the former case.
-/

namespace GroupOptimization.GeneralDeltaIP

open Binary Cap

/-- Three-connectivity with the cardinality convention of c388fcad589b5103. -/
def ThreeConnected {K ι : Type} [Field K] [Fintype ι] (L : Submodule K (ι → K)) : Prop :=
  4 ≤ Fintype.card ι ∧ ∀ S : Set ι,
    min 2 (min (Nat.card S) (Nat.card ↥(Sᶜ : Set ι))) ≤ cutOrder L S

namespace Three

def Bound {ι : Type} (L : Submodule ℚ (ι → ℚ)) (b : ℕ) : Prop :=
  ∀ {κ : Type} [Fintype κ] (M : Submodule ℚ (κ → ℚ)),
    Minor L M → ThreeConnected M → d₂ M ≤ b

/-- A bound for the three-connected minors gives an explicit bound for L. -/
def Estimate : Prop :=
  ∀ {ι : Type} [Fintype ι] (L : Submodule ℚ (ι → ℚ)) (b : ℕ),
    Bound L b → d₂ L + 1 ≤ 2 ^ (rho L - 1) * (max 1 b + 1)

/-- The remaining restoration problem can be restricted to three-connected inputs. -/
def Restoration : Prop :=
  ∀ D : ℕ, 1 ≤ D → ∀ b : ℕ, ∃ a : ℕ,
    ∀ {ι : Type} [Fintype ι] (L : Submodule ℚ (ι → ℚ)),
      rho L ≤ D → ThreeConnected L → Core.Bound L b → d₂ L ≤ a

def Equivalence : Prop := (Core.Restoration ↔ Restoration) ∧ (Core.TestedBound ↔ Restoration)

end Three

end GroupOptimization.GeneralDeltaIP
