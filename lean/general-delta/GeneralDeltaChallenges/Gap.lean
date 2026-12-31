import GeneralDeltaChallenges.Flags
import GeneralDeltaChallenges.Packing

/-! # Distance to regularity across a gap

In 2adcffdd0703a29d(1), contracting C and deleting D leaves the grade
between C and the complement of D. The two costs are projection ranks
in the original space and its dual, respectively.
-/

set_option autoImplicit false

namespace GroupOptimization.GeneralDeltaIP

open Binary Triangular Function Module

/-- Equation (1) for arbitrary disjoint sets of labels. -/
def MinorRankBound : Prop :=
  ∀ {ι : Type} [Fintype ι] (U : Submodule (ZMod 2) (ι → ZMod 2)) (C D : Set ι),
    Disjoint C D →
      regularDistance U ≤ regularDistance (Flag.grade U C Dᶜ) +
        finrank (ZMod 2) (project U C) + finrank (ZMod 2) (project (dual U) D)

/-- The regular gap and rank inequality for every active pair on a lift
whose triangular lists have length at most one. -/
def ActiveGapRank : Prop :=
  ∀ {ι : Type} [Fintype ι] {r : ℕ} (U : Submodule (ZMod 2) (ι → ZMod 2))
    (A : Matrix (Fin r) ι ℤ) (x : ι → ZMod 2) (t : Fin r → ZMod 2),
    Lifts A U → maxLength A ≤ 1 → x ∈ dual U → Apart x (cocycle A t) → pairing A x t ≠ 0 →
      Regular (Flag.grade U (support x) (support (cocycle A t))ᶜ) ∧
        regularDistance U ≤ finrank (ZMod 2) (project U (support x)) +
          finrank (ZMod 2) (project (dual U) (support (cocycle A t)))

/-- It suffices to bound the fully cross-disjoint lists on the given lift. -/
def FullActiveGapRank : Prop :=
  ∀ {ι : Type} [Fintype ι] {r : ℕ} (U : Submodule (ZMod 2) (ι → ZMod 2))
    (A : Matrix (Fin r) ι ℤ) (x : ι → ZMod 2) (t : Fin r → ZMod 2),
    Lifts A U → fullLength A ≤ 1 → x ∈ dual U → Apart x (cocycle A t) → pairing A x t ≠ 0 →
      Regular (Flag.grade U (support x) (support (cocycle A t))ᶜ) ∧
        regularDistance U ≤ finrank (ZMod 2) (project U (support x)) +
          finrank (ZMod 2) (project (dual U) (support (cocycle A t)))

open Saturation

/-- The cap-three case of 2adcffdd0703a29d(2) for every integral row
basis independent modulo two. The conclusion uses the saturated reduction. -/
def CapThreeActiveGap : Prop :=
  ∀ {ι : Type} [Fintype ι] {r : ℕ} (L : Submodule ℚ (ι → ℚ))
    (A : Matrix (Fin r) ι ℤ) (x : ι → ZMod 2) (t : Fin r → ZMod 2),
    Cap.AtMost L 3 → Cap.Presents A L →
    LinearIndependent (ZMod 2) (A.map (Int.castRingHom (ZMod 2))).row →
    x ∈ dual (modTwo L) → Apart x (cocycle A t) → pairing A x t ≠ 0 →
      Regular (Flag.grade (modTwo L) (support x) (support (cocycle A t))ᶜ) ∧
        d₂ L ≤ finrank (ZMod 2) (project (modTwo L) (support x)) +
          finrank (ZMod 2) (project (dual (modTwo L)) (support (cocycle A t)))

end GroupOptimization.GeneralDeltaIP
