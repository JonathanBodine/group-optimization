import GeneralDeltaChallenges.RecordsOrder

/-! # Keeping one gap from each pair -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Records

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Block PairRepair CyclicTest SquareTest

variable {I J K X Y E M F R C S T : Type}
    {d h k m n p r s t l b : ℕ}

def ends (v : Fin m → Fin 3 → Gap n) (i : Fin m) (a : Arm) :=
  tip (v i a.1) a.2

def single (r : Fin m → J) (i : Fin m) (_ : Unit) := r i

def derivativeAt (f : Bits Arm) (a : Fin 3) := f (a,false) + f (a,true)

structure Pattern (P : J → Bits (Rim n)) (h t : ℕ) where
  first : First P h t
  row : Fin t → J
  gaps : Fin t → Fin 3 → Gap n
  high : Bits Arm
  diag : Bits Arm
  low : Bits Arm
  firstOrdered : Orderly first.col
  ordered : Orderly (ends gaps)
  separate : independent first.col (ends gaps)
  outside : ∀ i j a, first.row i a ≠ row j
  rows : Injective row
  distinct : ∀ i, Injective (gaps i)
  margin : ∀ i a, safe h (ends gaps i a)
  vertical : across P first.row (ends gaps)
  horizontal : across P (single row) first.col
  constant : board P (single row) (ends gaps) (fun _ ↦ high) (fun _ ↦ diag) (fun _ ↦ low)
  change : ∀ a, derivativeAt diag a ≠ derivativeAt high a

def port (b : Fin 3 → Bool) (a : Arm) : Endpoint := ((a.1,b a.1),a.2)

def entries (w : Fin t → Entry (Gap n) J) := single (fun i ↦ (w i).row)

def filters (H D : Unit → Bits Endpoint) (b : Fin 3 → Bool) :=
  ∀ a, derivativeAt (D () ∘ port b) a ≠ derivativeAt (H () ∘ port b) a

def FilterGaps : Prop :=
  ∀ {J : Type} {n h t : ℕ} (P : J → Bits (Rim n)) (f : First P h t) (g : Second P f t)
    (H D L : Unit → Bits Endpoint), 2 ≤ t →
    board P (entries g.item) (endAt ∘ g.item) H D L → ∃ b, filters H D b

def Shrink : Prop :=
  ∀ {J : Type} {n h m l t : ℕ} (P : J → Bits (Rim n)) (f : First P h m) (g : Second P f l)
    (e : Fin t ↪o Fin m) (d : Fin t ↪o Fin l),
    ∃ (a : First P h t) (b : Second P a t), a.row = f.row ∘ e ∧ a.col = f.col ∘ e ∧
      b.item = g.item ∘ d

def Finish : Prop :=
  ∀ {J : Type} {n h t : ℕ} (P : J → Bits (Rim n)) (f : First P h t) (g : Second P f t)
    (H D L : Unit → Bits Endpoint) (b : Fin 3 → Bool), filters H D b →
    Orderly f.col → Orderly (endAt ∘ g.item) → independent f.col (endAt ∘ g.item) →
    across P f.row (endAt ∘ g.item) → across P (entries g.item) f.col →
    board P (entries g.item) (endAt ∘ g.item) H D L → Nonempty (Pattern P h t)

def Select : Prop :=
  ∀ h t : ℕ, 2 ≤ t → ∃ k r : ℕ, 2 ≤ r ∧ ∀ {J : Type} [Fintype J] {n : ℕ}
    (P : J → Bits (Rim n)), Laminar.forbidden P r → ¬changesAt (n := 4*n+3) P k →
      Nonempty (Pattern P h t)

end GroupOptimization.GeneralDeltaIP.Records
