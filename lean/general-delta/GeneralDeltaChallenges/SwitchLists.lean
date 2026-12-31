import GeneralDeltaChallenges.BlockTable
import GeneralDeltaChallenges.TableBasis

/-! # Independent toggles from two large tables on the same rows -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Switch

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Replication

variable {E I J V W R C : Type} {p q r m n k s L : ℕ}

/-- In each disjoint column pair the difference is a different unit
on the selected rows. -/
def Units (A : I → Bits V) (a : R → I) (x : R × Bool → V) :=
  Injective x ∧ ∀ i j, A (a i) (x (j,false)) - A (a i) (x (j,true)) = if i = j then 1 else 0

def OneList : Prop :=
  ∀ s : ℕ, ∃ n : ℕ, ∀ {I V : Type} [Fintype I] (A : I → Bits V),
    n ≤ Fintype.card I → Injective A →
      ∃ (a : Fin s → I) (x : Fin s × Bool → V), Injective a ∧ Units A a x

def TwoLists : Prop :=
  ∀ {R : Type} [Fintype R], ∃ n : ℕ, ∀ {I V W : Type} [Fintype I]
    (A : I → Bits V) (B : I → Bits W), n ≤ Fintype.card I → Injective A → Injective B →
      ∃ (a : R → I) (x : R × Bool → V) (y : R × Bool → W),
        Injective a ∧ Units A a x ∧ Units B a y

def Alternatives : Prop :=
  ∀ {I V : Type} [Fintype I] [AddCommGroup V] [Module (ZMod 2) V] (u v : I → V),
    LinearIndependent (ZMod 2) (fun i ↦ u i - v i) →
      ∃ b : I → Bool, LinearIndependent (ZMod 2) (fun i ↦ if b i then u i else v i)

def Diagonal : Prop :=
  ∀ {I : Type} [Fintype I] (A : I → Bits I),
    ∃ b : Bits I, Surjective (fun x : Bits I ↦ fun i ↦ A i ⬝ᵥ x + b i * x i)

def Rectangle : Prop :=
  ∀ m : ℕ, ∃ p q : ℕ, ∀ (A : Fin p → Fin q → Bits (Fin p))
    (B : Fin p → Fin q → Bits (Fin q)),
      ∃ (a : Fin m → Fin p) (b : Fin m → Fin q)
        (X Y : Fin m → Bits (Fin m)), Injective a ∧ Injective b ∧
        (∀ i j l, A (a i) (b j) (a l) = X i l) ∧
        (∀ i j l, B (a i) (b j) (b l) = Y j l)

end GroupOptimization.GeneralDeltaIP.Switch
