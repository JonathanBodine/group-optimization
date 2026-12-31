import GeneralDeltaChallenges.SlotSchemeCode

/-! # Producing a candidate by testing a proposed arrangement of the marks -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.PathSlots

open Finset Matrix Module Function
open GroupSFM GroupSFM.Machine GroupConstrainedIP PathCube PathTest BinaryCode PathMarks
open scoped Classical

variable {s r n m k : ℕ} {g : Fin m → Fin k} {T : Task s r n m}
    {b : Fin s → Bool} {x : Fin s → Fin m → Bits r}

def assesses (g : Fin m → Fin k) (t : Trial r n m) (p : Schema r k m) (a : Candidate r m) :=
  (a.ok → fits g t a.y) ∧ ∀ y, fits g t y → p.good g t y → a.ok ∧ merges y a.y

def trialInput (g : Fin m → Fin k) (t : Trial r n m) (p : Schema r k m) :=
  Value.pair (.pair (.idx 1) (.rat 1)) (.pair (.pair (.idx r) (.idx n))
    (.pair (points g) (.pair (trial t) p.encode)))

def TrialCheck : Prop :=
  ∀ {r n m k : ℕ} {g : Fin m → Fin k} {t : Trial r n m} {p : Schema r k m}
    {v : Fin k → Bits r} {X},
    PathBundle.Places t.U (Matrix.of p.w)ᵀ p.group v X →
    assesses g t p ⟨t.allowed ∧ agrees g t.z (p.apply v),p.apply v⟩

end GroupOptimization.GeneralDeltaIP.PathSlots
