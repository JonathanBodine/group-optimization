import GeneralDeltaChallenges.BorderChart

/-! # Copies with a common diagonal, upper and lower block -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Border

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Block PairRepair Strip Replication

variable {I J K L R C S T E F : Type} {U W : Space I} {x y z : Bits I}
    {A B D H P Q X Y Z : Set I} {h k m n r s w : ℕ}

structure Band (R C S T : Type) where
  middle : Chart R C S T
  upper : R → Bits C
  lower : R → Bits C

def rise (B : Band R C S T) := B.middle.entry + B.upper

def fall (B : Band R C S T) := B.middle.entry + B.lower

def tile (B : Band R C S T) (t : ℕ) : Chart (Fin t × R) (Fin t × C) S T :=
  ⟨fun i j ↦ if i.1 < j.1 then B.upper i.2 j.2 else
    if j.1 < i.1 then B.lower i.2 j.2 else B.middle.entry i.2 j.2,
   fun i ↦ B.middle.out i.2,fun j ↦ B.middle.feed j.2⟩

def slice (x : Bits (Fin n × R)) (i : Fin n) : Bits R := fun j ↦ x (i,j)

def Difference : Prop :=
  ∀ {R C S T : Type} [Fintype R] (B : Band R C S T) {n : ℕ}
    (x : Bits (Fin (n+1) × R)) (i : Fin n),
    let y := evaluate (tile B (n+1)).entry x
    slice y i.castSucc + slice y i.succ =
      evaluate (rise B) (slice x i.castSucc) + evaluate (fall B) (slice x i.succ)

def Last : Prop :=
  ∀ {R C S T : Type} [Fintype R] (B : Band R C S T) {n : ℕ}
    (x : Bits (Fin (n+1) × R)),
    slice (evaluate (tile B (n+1)).entry x) (Fin.last n) =
      evaluate (rise B) (slice x (Fin.last n)) + evaluate B.upper (∑ i, slice x i)

def Total : Prop :=
  ∀ {R C S T : Type} [Fintype R] (B : Band R C S T) {n : ℕ}
    (x : Bits (Fin n × R)),
    evaluate (tile B n).out x = evaluate B.middle.out (∑ i, slice x i)

def BandZero : Prop :=
  ∀ {R C S T : Type} [Fintype R] [Fintype C] [Nonempty R] (B : Band R C S T)
    (t : ℕ), 0 < t → Fintype.card R = Fintype.card C → detects (rise B) →
    (∀ x : Bits (Fin t × R), (∀ i j, slice (evaluate (tile B t).entry x) i =
      slice (evaluate (tile B t).entry x) j) → (∑ i, slice x i) = 0) →
    obstruction (tile B t)

end GroupOptimization.GeneralDeltaIP.Border
