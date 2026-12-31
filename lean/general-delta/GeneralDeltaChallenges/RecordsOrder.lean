import GeneralDeltaChallenges.RecordsRaw

/-! # Ordered roles on the four sides of the square -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Records

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Block PairRepair CyclicTest SquareTest

variable {I J K X Y E M F R C S T : Type}
    {d h k m n p r s t l b : ℕ}

structure Orderly (v : Fin m → I → Rim n) : Prop where
  sideEq : ∀ i j a, side (v i a) = side (v j a)
  atOne : ∀ i j a b, v i a < v i b ↔ v j a < v j b
  pair : ∀ i j u w, i < j → u < w → ∀ a b, v i a < v j b ↔ v u a < v w b
  apart : ∀ i j, i < j → ∀ a b, v i a ≠ v j b

def independent (v : Fin m → I → Rim n) (w : Fin l → K → Rim n) :=
  ∀ i j u d a b, (v i a ≠ w j b) ∧ (v i a < w j b ↔ v u a < w d b)

def block (P : J → Bits (Rim n)) (r : Fin m → I → J) (v : Fin l → K → Rim n)
    (i : Fin m) (j : Fin l) := fun a b ↦ P (r i a) (v j b)

def board (P : J → Bits (Rim n)) (r : Fin m → I → J) (v : Fin m → K → Rim n)
    (u d b : I → Bits K) :=
  (∀ i, block P r v i i = d) ∧
    ∀ i j, i < j → block P r v i j = u ∧ block P r v j i = b

def across (P : J → Bits (Rim n)) (r : Fin m → I → J) (v : Fin l → K → Rim n) :=
  ∀ i j a b, block P r v i j = block P r v a b

def orderCode (v : Fin m → I → Rim n) (i j : Fin m) :=
  (fun a ↦ side (v i a), fun a b ↦ decide (v i a < v j b))

def chartCode (P : J → Bits (Rim n)) (r : Fin m → I → J) (v : Fin m → K → Rim n)
    (i j : Fin m) :=
  (orderCode v i j,block P r v i j,block P r v j i)

def bothCode (P : J → Bits (Rim n)) (r : Fin m → I → J) (v : Fin m → K → Rim n)
    (s : Fin l → S → J) (w : Fin l → T → Rim n) (i : Fin m) (j : Fin l) :=
  ((fun a b ↦ decide (v i a < w j b)),block P r w i j,block P s v j i)

def Decode : Prop :=
  ∀ {I J K : Type} {n m k : ℕ} (P : J → Bits (Rim n)) (r : Fin m → I → J)
    (v : Fin m → K → Rim n), (∀ i j, i < j → ∀ a b, v i a ≠ v j b) →
    ∀ (e : Fin k ↪o Fin m), 2 ≤ k → steady (chartCode P r v) e →
    Orderly (v ∘ e) ∧ ∃ u d b, board P (r ∘ e) (v ∘ e) u d b

def Arrange : Prop :=
  ∀ (I K S T : Type) [Fintype I] [Fintype K] [Fintype S] [Fintype T] (t : ℕ), 2 ≤ t →
    ∃ m l : ℕ, ∀ {J : Type} {n : ℕ} (P : J → Bits (Rim n))
      (r : Fin m → I → J) (v : Fin m → K → Rim n)
      (s : Fin l → S → J) (w : Fin l → T → Rim n),
    (∀ i j, i < j → ∀ a b, v i a ≠ v j b) →
    (∀ i j, i < j → ∀ a b, w i a ≠ w j b) →
    (∀ i j a b, v i a ≠ w j b) →
    ∃ (e : Fin t ↪o Fin m) (d : Fin t ↪o Fin l), Orderly (v ∘ e) ∧ Orderly (w ∘ d) ∧
      independent (v ∘ e) (w ∘ d) ∧ across P (r ∘ e) (w ∘ d) ∧ across P (s ∘ d) (v ∘ e) ∧
      ∃ a b c, board P (s ∘ d) (w ∘ d) a b c

end GroupOptimization.GeneralDeltaIP.Records
