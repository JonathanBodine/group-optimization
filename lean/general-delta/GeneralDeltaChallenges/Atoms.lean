import GeneralDeltaChallenges.Coupled

/-!
# Integral atoms of a totally unimodular kernel

An atom is a nonzero ternary kernel vector with no nonempty proper
restriction in the kernel. A conformal sum preserves each absolute
coordinate sum as well as each signed sum.
-/

namespace GroupOptimization.GeneralDeltaIP.Gain

open Matrix

structure Atom {n e : ℕ} (E : Matrix (Fin e) (Fin n) ℤ) (f : Fin n → ℤ) : Prop where
  ker : E *ᵥ f = 0
  nz : f ≠ 0
  unit : ∀ a, |f a| ≤ 1
  indiv : ∀ v : Fin n → ℤ, E *ᵥ v = 0 → (∀ a, v a = 0 ∨ v a = f a) → v = 0 ∨ v = f

def Atomization : Prop :=
  ∀ {n e : ℕ} (E : Matrix (Fin e) (Fin n) ℤ), E.IsTotallyUnimodular →
    ∀ u : Fin n → ℤ, E *ᵥ u = 0 →
      ∃ (m : ℕ) (f : Fin m → Fin n → ℤ), (∀ i, Atom E (f i)) ∧
        (∀ a, ∑ i, f i a = u a) ∧ (∀ a, ∑ i, |f i a| = |u a|) ∧
        (∀ i a, min 0 (u a) ≤ f i a ∧ f i a ≤ max 0 (u a))

end GroupOptimization.GeneralDeltaIP.Gain
