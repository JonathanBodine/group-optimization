import GeneralDeltaChallenges.SwitchTriangle

/-! # Reversing an invertible block of exterior readings -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Switch

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Replication

variable {E I J V W R C : Type} {p q r m n k s L : ℕ}
    {a z : E → V} {A : I → Bits V} {x : R → V} {t : V → Option J}

open BoxGrid Subdivision

abbrev PairIndex (J : Type) := J × Bool
abbrev StripLabels (J : Type) := PairIndex J ⊕ J

def pairRows (A : PairIndex J → Bits V) : StripLabels J → Bits V :=
  Sum.elim A (fun j ↦ A (j,false) + A (j,true))

def strip [Fintype V] (a z : E → V) (A : PairIndex J → Bits V)
    (M : Bits (PairIndex J) →ₗ[ZMod 2] Bits (PairIndex J)) :
    Space ((E ⊕ StripLabels J) ⊕ PairIndex J) :=
  LinearMap.range ({
    toFun := fun v ↦ Sum.elim
      (Sum.elim (diff (ZMod 2) a z v.1)
        (Sum.elim v.2 (fun i ↦ v.2 (i,false) + v.2 (i,true))))
      (applyRows A v.1 + M v.2)
    map_add' := by intro x y; ext ((e|i)|r) <;> simp; cases i <;> simp; abel; abel
    map_smul' := by intro c x; ext ((e|i)|r) <;> simp [mul_add]; cases i <;> simp [mul_add]
  } : (Bits V × Bits (PairIndex J)) →ₗ[ZMod 2]
    Bits ((E ⊕ StripLabels J) ⊕ PairIndex J))

def Onto : Prop :=
  ∀ {I V : Type} [Fintype I] [Fintype V] (A : I → Bits V),
    LinearIndependent (ZMod 2) A ↔ Surjective (applyRows A)

def ExchangeRows : Prop :=
  ∀ {I V : Type} [Fintype I] [Fintype V] (A : I → Bits V) (S : Set V)
    (M : Bits I →ₗ[ZMod 2] Bits I), Bijective M →
    Even A → LinearIndependent (ZMod 2) (restrictions A S) →
      ∃ C, Even C ∧ LinearIndependent (ZMod 2) (restrictions C S) ∧
        ∀ x, M (applyRows C x) = applyRows A x

def StripMinor : Prop :=
  ∀ {E V J : Type} [Fintype V] (a z : E → V)
    (A C : PairIndex J → Bits V) (M : Bits (PairIndex J) →ₗ[ZMod 2] Bits (PairIndex J)),
    Injective M → (∀ x, M (applyRows C x) = applyRows A x) →
      HasMinor (strip a z A M) (system a z (pairRows C))

def StripLimit : Prop :=
  ∀ m h k, SparseLimit m h k →
    ∀ {E V J : Type} [Fintype E] [Fintype V] [Fintype J] (a z : E → V)
      (A : PairIndex J → Bits V) (S : Set V)
      (M : Bits (PairIndex J) →ₗ[ZMod 2] Bits (PairIndex J)), Bijective M →
      Even A → LinearIndependent (ZMod 2) (restrictions A S) → Mobile a z S h →
      ¬ HasMinor (strip a z A M) (Clique.gradient m) → Fintype.card J ≤ 4*k

end GroupOptimization.GeneralDeltaIP.Switch
