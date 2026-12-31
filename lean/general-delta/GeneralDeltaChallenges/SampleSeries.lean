import GeneralDeltaChallenges.TrackRamsey
import Mathlib.Order.Filter.Ultrafilter.Basic

/-! # Simultaneous sampling for finite lists of arbitrary length -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Sample

open Finset Function Filter
open scoped Classical

open Relations

variable {I J K X Y : Type} {a b k m n r s t h d l : ℕ}

def many (p : X × X → Prop) :=
  ∀ n : ℕ, ∃ f : Fin n → X, ∀ i j, i < j → p (f i,f j)

/-- Any finite collection of pair observations in the ultrafilter
is realized simultaneously on arbitrarily long ordered lists. -/
structure Series (X : Type) where
  pair : Ultrafilter (X × X)
  spread : ∀ {p : X × X → Prop}, (∀ᶠ x in pair, p x) → many p

def Series.one (G : Series X) := G.pair.map Prod.fst

def Split : Prop :=
  ∀ {X : Type} {p q : X × X → Prop}, many (fun z ↦ p z ∨ q z) → many p ∨ many q

def Realize : Prop :=
  ∀ {X : Type} {p : X × X → Prop}, many p → ∃ G : Series X, ∀ᶠ z in G.pair, p z

def Project : Prop :=
  ∀ {X : Type} (G : Series X) (p : X → Prop),
    ((∀ᶠ x in G.one, p x) ↔ ∀ᶠ z : X × X in G.pair, p z.1) ∧
    ((∀ᶠ x in G.one, p x) ↔ ∀ᶠ z : X × X in G.pair, p z.2)

def Stable : Prop :=
  ∀ {X I : Type} [Finite I] (G : Ultrafilter X) (f : X → I), ∃ i, ∀ᶠ x in G, f x = i

end GroupOptimization.GeneralDeltaIP.Sample
