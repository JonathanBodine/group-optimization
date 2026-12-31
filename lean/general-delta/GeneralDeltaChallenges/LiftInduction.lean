import GeneralDeltaChallenges.RankLift

/-!
# Two separate inputs to the induction on gain rank

In the first step, a bounded union of parts loses gain rank after
boundedly many deletions. In the second, the support retains all the
rank after those deletions and has a point uniformly inside its box.
The constants may differ between the two steps.
-/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Gain

open Matrix Finset

def unionSupport {N m : ℕ} (f : Fin m → Fin N → ℤ) (A : Finset (Fin m)) : Finset (Fin N) :=
  univ.filter (fun j ↦ ∃ i ∈ A, f i j ≠ 0)

/-- Losing one gain dimension on bounded unions of a maximum partition.
Only the unsigned supports enter the hypothesis. -/
def ThinUnions (a d : ℕ) : Prop :=
  ∀ c : ℕ, ∃ k : ℕ, ∀ {N h r : ℕ} (T : Matrix (Fin h) (Fin N) ℤ)
    (W : Matrix (Fin r) (Fin N) ℤ), r ≤ a + 1 → BoundedStack T W d →
    ∀ (z : Fin N → ℤ), (∀ i, z i = 0 ∨ z i = 1) → T *ᵥ z = 0 →
    ∀ {m : ℕ} (f : Fin m → Fin N → ℤ), Maximum T z f →
    ∀ A : Finset (Fin m), A.card ≤ c →
      ∃ S : Finset (Fin N), S.card ≤ k ∧ gainRank T W (unionSupport f A \ S) ≤ a

/-- On supports robust under c deletions, every sufficiently divisible
gain attained uniformly in the interior is attained by a word. -/
def InteriorWords (a d : ℕ) : Prop :=
  ∃ c L : ℕ, 0 < L ∧
    ∀ {N h : ℕ} (T : Matrix (Fin h) (Fin N) ℤ) (W : Matrix (Fin a) (Fin N) ℤ),
      BoundedStack T W d → ∀ F : Finset (Fin N),
      (∀ S : Finset (Fin N), S.card ≤ c → gainRank T W (F \ S) = a) →
      ∀ (x : Fin N → ℝ) (p : Fin a → ℤ), On F x →
        (∀ i ∈ F, 1 / (2 * (d.factorial : ℝ)) ≤ x i ∧ x i ≤ 1 / 2) →
        realMatrix T *ᵥ x = 0 → realMatrix W *ᵥ x = (L : ℝ) • realGain p →
        ∃ y : Fin N → ℤ, (∀ i, y i = 0 ∨ y i = 1) ∧ T *ᵥ y = 0 ∧ W *ᵥ y = (L : ℤ) • p

def LocalStep : Prop :=
  ∀ a d, SmallLift a (roundCap a d) → ThinUnions a d → UnionRounding (a + 1) d

def InteriorStep : Prop :=
  ∀ a d, SmallLift a (roundCap a d) → TUSplitting (a + 1) d →
    InteriorWords (a + 1) d → SmallLift (a + 1) d

def FirstLift : Prop := ∀ d, 0 < d → SmallLift 1 d

def ThinSupports : Prop := ∀ a d, 0 < a → 0 < d → ThinUnions a d

def InteriorRecovery : Prop :=
  ∀ a d, 2 ≤ a → 0 < d → TUSplitting a d → InteriorWords a d

def LiftInduction : Prop :=
  ThinSupports → InteriorRecovery → GeneralSplitting ∧ GeneralLift

end GroupOptimization.GeneralDeltaIP.Gain
