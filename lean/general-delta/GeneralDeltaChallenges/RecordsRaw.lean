import GeneralDeltaChallenges.RecordsThin

/-! # Selecting the rows and positions before thinning -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Records

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Block PairRepair CyclicTest SquareTest

variable {I J K X Y E M F R C S T : Type}
    {d h k m n p r s t l b : ℕ}

structure First (P : J → Bits (Rim n)) (h m : ℕ) where
  row : Fin m → Bool → J
  col : Fin m → Fin 3 → Rim n
  above : Bool → Bits (Fin 3)
  below : Bool → Bits (Fin 3)
  rows : Injective (uncurry row)
  cols : Injective (uncurry col)
  margin : ∀ i a, safe h (col i a)
  diag : ∀ i a b, P (row i a) (col i b) = above a b + Laminar.triple a b
  upper : ∀ i j, i < j → ∀ a b, P (row i a) (col j b) = above a b
  lower : ∀ i j, i < j → ∀ a b, P (row j a) (col i b) = below a b

abbrev Arm := Fin 3 × Bool
abbrev Endpoint := Arm × Bool

def endAt (u : Entry (Gap n) J) (a : Endpoint) := tip (u.pair a.1.1 a.1.2) a.2

structure Second (P : J → Bits (Rim n)) (f : First P h m) (l : ℕ) where
  item : Fin l → Entry (Gap n) J
  different : ∀ i, Injective (uncurry (item i).pair)
  margin : ∀ i a, safe h (endAt (item i) a)
  distinct : ∀ i j, i < j → ∀ a b, endAt (item i) a ≠ endAt (item j) b
  apart : ∀ i j a b, f.col i a ≠ endAt (item j) b
  rows : Injective (fun i ↦ (item i).row)
  away : ∀ i j a, f.row i a ≠ (item j).row
  opposite : ∀ i a, diff P (item i).row ((item i).pair a false) ≠
    diff P (item i).row ((item i).pair a true)
  equal : ∀ i j, i < j → ∀ a, diff P (item i).row ((item j).pair a false) =
    diff P (item i).row ((item j).pair a true)

def Trim : Prop :=
  ∀ {J : Type} {n h m : ℕ} (P : J → Bits (Rim n)),
    Laminar.forbidden P (8*h + m) → Nonempty (First P h m)

def Sample : Prop :=
  ∀ h m l : ℕ, ∃ k : ℕ, ∀ {J : Type} [Fintype J] {n : ℕ}
    (P : J → Bits (Rim n)) (f : First P h m), ¬changesAt (n := 4*n+3) P k →
      Nonempty (Second P f l)

def Raw : Prop :=
  ∀ h m l : ℕ, ∃ k r : ℕ, 2 ≤ r ∧ ∀ {J : Type} [Fintype J] {n : ℕ}
    (P : J → Bits (Rim n)), Laminar.forbidden P r → ¬changesAt (n := 4*n+3) P k →
      ∃ f : First P h m, Nonempty (Second P f l)

end GroupOptimization.GeneralDeltaIP.Records
