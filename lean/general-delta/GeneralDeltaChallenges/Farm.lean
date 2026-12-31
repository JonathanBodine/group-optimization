import GeneralDeltaChallenges.SiteMotion
import GeneralDeltaChallenges.TrioPath

/-! # A family of private sites with common integral heights -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Terrain.Sorted

open Finset
open scoped Classical

open Matrix Gain GroupSFM GroupSFM.Machine

variable {n s k : ℕ}

def Site.input (D : Site n k) : Value :=
  .pair (.integerMatrix D.T) (.pair (.integerVector D.a) (.pair (.integerVector D.b)
    (.pair (.integerVector D.c) (.pair D.I.input (.integerVector D.w)))))

structure Farm (n s : ℕ) where
  N : Fin s → ℕ
  K : Fin s → ℕ
  site : ∀ i, Site (N i) (K i)
  path : Fin s → Placement n

namespace Farm

variable (F : Farm n s)

abbrev Word := ∀ i, Fin (F.N i) → ℤ

def input : Value :=
  .pair (.idx n) (.pair (.vec s fun i => (F.site i).input)
    (.vec s fun i => .integerMatrix (Terminals.pathMatrix (F.path i))))

def encode (x : F.Word) : Value := .vec s fun i => .integerVector (x i)

def accepts (h : Fin n → ℤ) (x : F.Word) : Prop :=
  ∀ i, (F.site i).accepts (place (F.path i) h) (x i)

def price (x : F.Word) : ℤ := ∑ i, (F.site i).w ⬝ᵥ (x i)

def gain {H : Type} [AddCommGroup H] (γ : ∀ i, Fin (F.N i) → H) (x : F.Word) : H :=
  ∑ i, Gain.label (γ i) (x i)

def Legal (y : Fin n → ℤ) : Prop :=
  ∀ i, (F.site i).doubled (place (F.path i) y)

def score (y : Fin n → ℤ) : ℤ :=
  ∑ i, (F.site i).doubleScore (place (F.path i) y)

def tilted (w : Fin n → ℤ) (m : ℤ) (y : Fin n → ℤ) : ℤ :=
  m * F.score y + ∑ i, w i * y i

def Valid : Prop := ∀ i, (F.site i).Valid

def Limits (B : ℕ) : Prop :=
  ∀ h x, F.accepts h x → ∀ i, |h i| ≤ (B:ℤ)

def Packed (q : ℕ) : Prop :=
  ∃ A : Matrix (Fin (s*3)) (Fin n) ℤ,
    Stable.Clause.Packing (Gain.Reading.physical A) q ∧
    ∀ i, Terminals.Placed (Terminals.rows A i) (F.path i)

end Farm

end GroupOptimization.GeneralDeltaIP.Terrain.Sorted
