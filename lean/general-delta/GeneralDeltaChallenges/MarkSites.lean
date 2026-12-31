import GeneralDeltaChallenges.MarkPaint
import GeneralDeltaChallenges.MarkArms

/-! # Connected sites for contracting a family of six-edge configurations -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Mark

open Finset Matrix Module Binary Function Block Wing
open scoped Classical

variable {ι C V : Type} {n : ℕ}

abbrev Site := Fin 3 ⊕ Bool

def across (G : Ends ι V) (i : ι) (A B : Set V) : Prop :=
  ∃ x ∈ A, ∃ y ∈ B, Meets G i x y

def Reads (G : Ends ι V) (e : Fin 3 → ι) (S : Site → Set V) (star outside : Bool) : Prop :=
  if star then ∀ j, across G (e j) (S (.inl j)) (S (.inr outside))
  else across G (e 0) (S (.inl 0)) (S (.inl 1)) ∧
       across G (e 1) (S (.inl 0)) (S (.inl 2)) ∧
       across G (e 2) (S (.inl 1)) (S (.inl 2))

structure Sites (G : Ends ι V) (W : Set V) (S : Fin n → Site → Set V) : Prop where
  small : W.Subsingleton
  joined : ∀ i j, Joined G Set.univ (S i j)
  apart : ∀ i j k, j ≠ k → Disjoint (S i j) (S i k)
  share : ∀ i i' j k, i ≠ i' → S i j ∩ S i' k ⊆ W

def ContractSites : Prop :=
  ∀ {ι V : Type} {n : ℕ} (G : Ends ι V) (W : Set V) (S : Fin n → Site → Set V)
    (r f : Fin n → Fin 3 → ι) (cog : Bool) (b : Fin n → Bool),
    Sites G W S → (∀ i, Reads G (r i) (S i) cog false) →
    (∀ i, Reads G (f i) (S i) (b i) true) →
      ∃ H, Paints cog b (panel (tension G) H r f)

def ExhibitPaint : Prop :=
  ∀ {ι C V : Type} [Fintype ι] [Fintype C] {n : ℕ} (G : Ends ι V)
    (e : C → Fin 3 → ι) (τ : Fin n → C) (f : Fin n → Fin 3 → ι)
    (cog : Bool) (b : Fin n → Bool) (H : Set ι), Injective τ →
    (∀ i j k l, e (τ i) j ≠ f k l) → Paints cog b (panel (tension G) H (e ∘ τ) f) →
      Exhibits (model G cog) e univ n

end GroupOptimization.GeneralDeltaIP.Mark
