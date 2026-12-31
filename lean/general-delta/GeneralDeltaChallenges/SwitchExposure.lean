import GeneralDeltaChallenges.SwitchInterior

/-! # Turning physical pins on equations into extra readings on the graph -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Switch

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Replication

variable {E I J V W R C : Type} {p q r m n k s L : ℕ}
variable {F : Type} {a z : E → V} {T : Relations.Rel F V} {H : Set (F ⊕ V)}
    {piv : I → F} {f : TableEdit.Chart I (F ⊕ V)}

open PotentialTable TableEdit TableCut

def rows (f : Chart I (F ⊕ V)) (i : I) := marks F V (entry f i)

def charted (T : Relations.Rel F V) (H : Set (F ⊕ V)) (p : I → F)
    (f : Chart I (F ⊕ V)) :=
  H ⊆ physical F V ∧ Injective p ∧ Identity (Sum.inl ∘ p) f ∧
    LinearMap.range f = Block.center T H

def FreeRows : Prop :=
  ∀ {F V I : Type} [Fintype F] [Fintype V] [Fintype I]
    (T : Relations.Rel F V) (H : Set (F ⊕ V)) (p : I → F) (f : Chart I (F ⊕ V)),
    charted T H p f → EvenMarks T → Even (rows f)

def Expose : Prop :=
  ∀ {F V E I : Type} [Fintype F] [Fintype V] [Fintype E] [Fintype I]
    (a z : E → V) (T : Relations.Rel F V) (H : Set (F ⊕ V))
    (p : I → F) (f : Chart I (F ⊕ V)), charted T H p f →
    HasMinor (display a z T) (system a z (rows f))

def RowsIndependent : Prop :=
  ∀ {F V I : Type} [Fintype F] [Fintype V] [Fintype I]
    (T : Relations.Rel F V) (H : Set (F ⊕ V)) (p : I → F) (f : Chart I (F ⊕ V)),
    charted T H p f →
      Fintype.card I = finrank (ZMod 2) (Block.center T H) ∧
      ∀ X : Set V, Spans (Block.center T H) (Sum.inr '' X) →
        LinearIndependent (ZMod 2) (restrictions (rows f) X)

def ReadBasis : Prop :=
  ∀ {F V E : Type} [Fintype F] [Fintype V] [Fintype E] (a z : E → V)
    (T : Relations.Rel F V) (X Y : Set V) (H : Set (F ⊕ V)) (m : ℕ),
    Faithful T → EvenMarks T → Shows T (physical F V) (Sum.inr '' X) (Sum.inr '' Y) m H →
      ∃ (I : Type) (_ : Fintype I) (A : I → Bits V), Fintype.card I = m ∧ Even A ∧
        HasMinor (display a z T) (system a z A) ∧
        LinearIndependent (ZMod 2) (restrictions A X) ∧
        LinearIndependent (ZMod 2) (restrictions A Y)

end GroupOptimization.GeneralDeltaIP.Switch
