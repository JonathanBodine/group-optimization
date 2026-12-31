import GeneralDeltaChallenges.BoxFinish
import GeneralDeltaChallenges.PairPricing

/-! # Signed incidence readings and an integral left inverse -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Gain

open Finset Matrix Module GroupSFM GroupSFM.Machine GroupConstrainedIP Cap
open scoped Classical

namespace Reading

open Stable.Clause (Literal)
open Stable.Box (act atLit)

variable {N m : ℕ}

def unit (i : Literal (Fin m)) (j : Fin m) : ℤ := if j = i.1 then act i.2 1 else 0

def Simple (v : Fin m → ℤ) :=
  v = 0 ∨ (∃ i, v = unit i) ∨ ∃ i j : Literal (Fin m), i.1 ≠ j.1 ∧ v = unit i + unit j

/-- The two readings for a coordinate are its upper and negated lower constraints. -/
def row (A : Matrix (Fin N) (Fin m) ℤ) (e : Literal (Fin N)) : Fin m → ℤ :=
  fun i ↦ act e.2 (A e.1 i)

def physical (A : Matrix (Fin N) (Fin m) ℤ) : Stable.Clause.System (Fin m) where
  allowed _ := True
  ban i j := i.1 ≠ j.1 ∧ ∃ e, row A e = unit i + unit j
  symm := by
    rintro i j ⟨ne,e,h⟩
    exact ⟨ne.symm,e,by rw [add_comm];exact h⟩
  diff := fun h ↦ h.1

structure Chart (N : ℕ) where
  m : ℕ
  A : Matrix (Fin N) (Fin m) ℤ
  R : Matrix (Fin m) (Fin N) ℤ

namespace Chart

variable (B : Chart N)

def proj := 1 - B.A * B.R

def input := Value.pair (.integerMatrix B.A) (.integerMatrix B.R)

structure Ready (q : ℕ) : Prop where
  simple : ∀ e, Simple (row B.A e)
  left : B.R * B.A = 1
  small : ∀ i j, |B.R i j| ≤ 1
  packing : Stable.Clause.Packing (physical B.A) q

end Chart

def display (q : ℕ) : Encoding := fun N X z ↦
  ∃ B : Chart N, z = B.input ∧ X = rowSpace B.proj ∧ B.Ready q

def Representation : Prop := ∀ q, Represents (display q) (Flow.PureAny q)

def Pricing : Prop := ∀ q D, BasePricing (display q) D

end Reading

end GroupOptimization.GeneralDeltaIP.Gain
