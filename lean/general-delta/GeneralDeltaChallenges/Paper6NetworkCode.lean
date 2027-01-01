import GeneralDeltaChallenges.Paper6Reduction

/-! # Theorem 6.3, computing all output rows and site labels

The two matrices of each wing are written in the physical order of
its listed labels. The identity columns are in T and zero in A.
The charts are the fixed block formulas in Paper6Charts.
-/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Paper.S6.Arity.Local

open Matrix Function Polyhedra Binary PortMinor PortMap
open GroupSFM GroupSFM.Machine GroupConstrainedIP
open PathTest (points)
open scoped Classical

variable {h m n p v : ℕ}

def Wing.data (U : Wing v n) : Value :=
  .pair (.integerMatrix U.T) (.pair (.integerMatrix U.A) (points U.sites))

def Network.data (R : Network m n v) : Value :=
  .pair (.idx (v+1)) (.pair (points R.original)
    (.vec n fun i ↦ .pair (points (R.label i)) (R.piece i).data))

def Input.data (B : Input h m n) : Value :=
  .pair (RecoverRegular.capSource B.privateRows) (.integerMatrix B.exportRows)

def WingCode : Prop :=
  ∀ {Ω : Type} {src : Ω → Value} {n p v : Ω → ℕ}
    {B : ∀ i, Board (Fin (n i)) (p i)}
    {u w : ∀ i, Fin 3 → Fin (v i+1)},
    BitData src (fun _ ↦ .pair (.idx 1) (.rat 1)) →
    BitData src (fun i ↦ PortChart.boardData (B i)) →
    BitData src (fun i ↦ points (u i)) → BitData src (fun i ↦ points (w i)) →
    (∀ i, (B i).Valid) →
    (∀ i (x : Fin (v i+1) → ℚ), let d := Charts.diff (u i) (w i) x
      d 2 = d 0 + d 1 ∧ ((B i).a = 0 → d 0 = 0) ∧ ((B i).b = 0 → d 1 = 0)) →
    (∀ i (s t : ℚ), ((B i).a = 0 → s = 0) → ((B i).b = 0 → t = 0) →
      ∃ x, Charts.diff (u i) (w i) x 0 = s ∧ Charts.diff (u i) (w i) x 1 = t) →
    ∃ U : ∀ i, Wing (v i) (n i), BitData src (fun i ↦ (U i).data) ∧
      ∀ i, (U i).Valid ∧ ∀ (x : Fin (v i+1) → ℚ) (y : Fin (n i) → ℚ),
        (U i).realizes x y ↔
        y - (Charts.diff (u i) (w i) x 0 • Charts.rval (B i).a +
          Charts.diff (u i) (w i) x 1 • Charts.rval (B i).b) ∈ Cap.rowSpace (B i).T

def NetworkCode : Prop :=
  ∀ {Ω : Type} {src : Ω → Value} {h m n : Ω → ℕ}
    {B : ∀ i, Input (h i) (m i) (n i)},
    BitData src (fun i ↦ (B i).data) → (∀ i, (B i).Ready) →
    ∃ (v : Ω → ℕ) (R : ∀ i, Network (m i) (n i) (v i)),
      BitData src (fun i ↦ (R i).data) ∧ ∀ i, (R i).Valid (B i)

end GroupOptimization.GeneralDeltaIP.Paper.S6.Arity.Local
