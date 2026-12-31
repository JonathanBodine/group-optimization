import GeneralDeltaChallenges.TableCommon
import GeneralDeltaChallenges.TableLabels

/-! # Pivoting on physical labels and correcting parity at one vertex -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.PotentialTable

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Replication Subdivision

variable {E F I V M W : Type} {a z : I → V} {T S : Relations.Rel F V} {U : Relations.Rel F I}
    {d : I → ℕ} {w : Bits F} {u : Bits V} {x : Bits I} {y : Bits (F ⊕ V)}

open TableEdit

def physical (F V : Type) := Set.range (Sum.inl : F → F ⊕ V)

def Pivots : Prop :=
  ∀ {F V : Type} [Fintype F] [Fintype V] (T : Relations.Rel F V), Faithful T →
    ∃ (I : Type) (_ : Fintype I) (p : I → F) (f : Chart I (F ⊕ V)),
      Injective p ∧ Identity (Sum.inl ∘ p) f ∧ LinearMap.range f = T

def Full : Prop :=
  ∀ {F V I : Type} (p : I → F) (f : Chart I (F ⊕ V)), Identity (Sum.inl ∘ p) f →
    Faithful (LinearMap.range f)

def ParityFix : Prop :=
  ∀ {F V I : Type} [Fintype I] [Fintype V] (o : V) (p : I → F) (f : Chart I (F ⊕ V)),
    Identity (Sum.inl ∘ p) f →
      ∃ g, Identity (Sum.inl ∘ p) g ∧ EvenMarks (LinearMap.range g) ∧
        loss f g ≤ 1 ∧ ∀ x e, e ≠ Sum.inr o → g x e = f x e

end GroupOptimization.GeneralDeltaIP.PotentialTable
