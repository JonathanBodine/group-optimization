import GeneralDeltaChallenges.CrossPattern

/-! # Simultaneously realizing the observations on every finite selection -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Cross

open Finset Function Filter
open scoped Classical

open Relations Border Timed Sample

variable {I J K X Y R C S T V W : Type} {a b k m n r s t h d l : ℕ}

structure Observes (G : Series X) (D : X → Data V W S T)
    (p : R → X → V) (q : C → X → W) (P : Pattern R C S T) : Prop where
  good : ∀ᶠ x in G.one, admissible (D x)
  same : ∀ᶠ z : X × X in G.pair, D z.1 = D z.2
  out : ∀ i, ∀ᶠ x in G.one, (D x).out (p i x) = P.inner.out i
  feed : ∀ j, ∀ᶠ x in G.one, (D x).feed (q j x) = P.inner.feed j
  diag : ∀ i j b, ∀ᶠ x in G.one, reading (D x) (p i x) (q j x) b = reading P.inner i j b
  above : ∀ i j b, ∀ᶠ z : X × X in G.pair,
    reading (D z.1) (p i z.1) (q j z.2) b = P.upper i j
  below : ∀ i j b, ∀ᶠ z : X × X in G.pair,
    reading (D z.2) (p i z.2) (q j z.1) b = P.lower i j

def Extract : Prop :=
  ∀ {X V W R C S T : Type} [Fintype S] [Fintype T]
    (G : Series X) (D : X → Data V W S T) (p : R → X → V) (q : C → X → W),
    (∀ᶠ x in G.one, admissible (D x)) → (∀ᶠ z : X × X in G.pair, D z.1 = D z.2) →
    (∀ i j, ∀ᶠ z : X × X in G.pair,
      (D z.1).jump (p i z.1) (q j z.2) = 0 ∧ (D z.2).jump (p i z.2) (q j z.1) = 0) →
    ∃ P, Observes G D p q P

def Consistent : Prop :=
  ∀ {X V W R C S T : Type}
    {G : Series X} {D : X → Data V W S T} {p : R → X → V} {q : C → X → W}
    {P : Pattern R C S T}, Observes G D p q P → consistent P

end GroupOptimization.GeneralDeltaIP.Cross
