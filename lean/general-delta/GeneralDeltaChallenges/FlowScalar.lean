import GeneralDeltaChallenges.FlowPrivate
import GeneralDeltaChallenges.FlowScalarNetwork

/-! # Scalar pricing of a three-terminal menu by a binary directed network -/

namespace GroupOptimization.GeneralDeltaIP.FlowScalar

open FlowPrivate ResiduePatterns GroupSFM.Machine

structure Gadget where
  n : ℕ
  m : ℕ
  tail : Fin m → Fin (3+n)
  head : Fin m → Fin (3+n)
  cost : Fin m → ℤ
  base : Triple
  offset : ℤ

namespace Gadget

variable {G : Type} [AddCommGroup G] (D : Gadget)

def input : Value :=
  .pair (.idx D.n) (.pair (.vec D.m fun i ↦ .idx (D.tail i).val)
    (.pair (.vec D.m fun i ↦ .idx (D.head i).val)
      (.pair (.integerVector D.cost) (.pair (.integerVector D.base) (.rat D.offset)))))

def Allowed (x : Fin D.m → ℤ) :=
  (∀ i, Bit (x i)) ∧ ∀ j : Fin D.n, net D.tail D.head x (j.natAdd 3) = 0

def key (x : Fin D.m → ℤ) : Triple :=
  fun i ↦ D.base i + net D.tail D.head x (i.castAdd D.n)

def price (x : Fin D.m → ℤ) := D.offset + ∑ i, D.cost i * x i

structure Valid (T : Menu G) : Prop where
  loopless : ∀ i, D.tail i ≠ D.head i
  read : ∀ x, D.Allowed x → ∃ j, T.q j = D.key x ∧ T.c j ≤ D.price x
  route : ∀ j, ∃ x, D.Allowed x ∧ D.key x = T.q j ∧ D.price x ≤ T.c j

end Gadget

def ScalarPricing : Prop :=
  ∀ {Ω : Type} {src : Ω → Value} {g : Ω → ℕ} {G : Ω → Type} [∀ i, AddCommGroup (G i)]
    {e : ∀ i, Fin (g i) ≃ G i} {T : ∀ i, Menu (G i)},
    BitData src (fun _ ↦ .pair (.idx 1) (.rat 1)) →
    BitData src (fun i ↦ (T i).input (e i)) →
    (∀ i, 0 < (T i).size) → (∀ i, (T i).Exchange) →
    ∃ D : Ω → Gadget, BitData src (fun i ↦ (D i).input) ∧ ∀ i, (D i).Valid (T i)

end GroupOptimization.GeneralDeltaIP.FlowScalar
