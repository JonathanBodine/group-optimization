import GeneralDeltaChallenges.Devices
import GeneralDeltaChallenges.MixedLabels

/-!
# High transfers with linear tags

All large reversible directions are included in a subgroup of the
trace lattice. The quoted prices on this subgroup specify actual
binary lifts on a bounded box. A low transfer can be combined with
any of the permitted motions, modulo private labels.
-/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Packing

def Box (J : ℕ) (t : Transfer) : Prop := ∀ i, |t i| ≤ (J : ℤ)

variable {G : Type} [AddCommGroup G] (A : Arm G) (m J : ℕ)

structure Motion where
  space : AddSubgroup Transfer
  price : Transfer →+ Tag G
  capture : ∀ t, Root t → A.High m t → t ∈ space
  linear : ∀ t ∈ space, Box (2*J+2) t → A.Attains t (price t).1 (price t).2
  mixed : ∀ s a v, Tiny s → A.Attains s a v → ∀ t ∈ space, Box J t →
    ∃ c, A.Attains (s+t) c (v + (price t).2) ∧ c - (a + (price t).1) ∈ A.privateGroup

def Motions : Prop :=
  ∀ g J : ℕ, 0 < g → ∃ m : ℕ, 0 < m ∧
    ∀ {G : Type} [AddCommGroup G] [Fintype G], Fintype.card G ≤ g →
      ∀ A : Arm G, A.Quiet → Nonempty (Motion A m J)

end GroupOptimization.GeneralDeltaIP.Packing
