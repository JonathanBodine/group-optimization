import GeneralDeltaChallenges.ReadingBox

/-! # Preserving objectives, labels and feasibility in the reading chart -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Gain

open Finset Matrix Module GroupSFM GroupSFM.Machine GroupConstrainedIP Cap
open scoped Classical

namespace Reading

variable {N m : ℕ}

def shifted (A : Matrix (Fin N) (Fin m) ℤ) (L : Labelling.{0} N) (z : Fin N → ℤ) :
    Labelling.{0} m where
  G := L.G
  m := L.m
  e := L.e
  add := L.add
  γ j := label L.γ (A.col j)
  r := L.r - label L.γ z

def price (A : Matrix (Fin N) (Fin m) ℤ) (c : Fin N → ℤ) := -(Aᵀ *ᵥ c)

def reply (J : Base) (B : Chart J.n) (I : Box J.n) (z : Fin J.n → ℤ)
    (a : Stable.Box.Result B.m) : Value :=
  if a.ok ∧ constants B.A I z ∧ J.T *ᵥ z = J.f then
    withResult (.integerVector (lift B.A z a.x))
  else noResult

def Translate : Prop :=
  ∀ {N m : ℕ} (A : Matrix (Fin N) (Fin m) ℤ) (L : Labelling.{0} N)
    (z c : Fin N → ℤ) (x : Fin m → ℤ),
    (label L.γ (lift A z x) = L.r ↔
      Stable.Box.tag (shifted A L z).γ x = (shifted A L z).r) ∧
    c ⬝ᵥ lift A z x = c ⬝ᵥ z - price A c ⬝ᵥ x

def Decode : Prop :=
  ∀ {q : ℕ} (J : Base) (B : Chart J.n) (I : Box J.n) (z c : Fin J.n → ℤ)
    (a : Stable.Box.Result B.m), rowSpace J.T = rowSpace B.proj → B.Ready q →
    (∀ x, J.T *ᵥ x = J.f → B.proj *ᵥ x = z) →
    Stable.Box.correct (system B.A I z) (price B.A c) (shifted B.A J.L z) a →
      J.optimal I c (reply J B I z a)

end Reading

end GroupOptimization.GeneralDeltaIP.Gain
