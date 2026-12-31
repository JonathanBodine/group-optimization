import GeneralDeltaChallenges.BorderArcs
import GeneralDeltaChallenges.PiercingTwo

/-! # Ordered samples with common blocks and borders -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Track

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Border

variable {I J K L R C S T E F P Q : Type} {A : Chart R C S T}
    {a b k m n r s t h : ℕ}

def Thin : Prop :=
  ∀ t k : ℕ, ∃ n : ℕ, ∀ {m : ℕ}, n ≤ m → ∀ {I : Type} [Fintype I],
    Fintype.card I ≤ k → ∀ col : Fin m → Fin m → I, ∃ e : Fin t ↪o Fin m,
    ∀ i j u v, i < j → u < v → col (e i) (e j) = col (e u) (e v)

def recurring (A : Chart R C S T) (B : Band I J S T)
    (p : Fin n → I → R) (q : Fin n → J → C) :=
  pick A (uncurry p) (uncurry q) = tile B n

def Uniform : Prop :=
  ∀ {I J : Type} [Fintype I] [Fintype J] (h k t : ℕ), 2 ≤ t →
    ∃ n : ℕ, ∀ {R C S T L : Type} [Fintype S] [Fintype T] [Fintype L] {m : ℕ},
    Fintype.card S ≤ h → Fintype.card T ≤ h → Fintype.card L ≤ k → n ≤ m →
    ∀ (A : Chart R C S T) (p : Fin m → I → R) (q : Fin m → J → C) (col : Fin m → Fin m → L),
    ∃ (e : Fin t ↪o Fin m) (B : Band I J S T), recurring A B (p ∘ e) (q ∘ e) ∧
      (∀ i j u v, i < j → u < v → col (e i) (e j) = col (e u) (e v))

def UniformValid : Prop :=
  ∀ {R C S T I J : Type} {n : ℕ} (A : Chart R C S T) (B : Band I J S T)
    (p : Fin n → I → R) (q : Fin n → J → C), valid A → Injective (uncurry p) →
    Injective (uncurry q) → recurring A B p q → valid (tile B n)

end GroupOptimization.GeneralDeltaIP.Track
