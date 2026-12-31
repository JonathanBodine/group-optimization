import GeneralDeltaChallenges.MatesOrder

/-! # Splitting a matching at broken adjacencies -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Mates

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Border Timed Signal

variable {I J K L R C S T E F V W : Type}
    {a b k m n r s t h d l : ℕ}

def earlier (M : Matching n) (u : Label n) :=
  {e ∈ breaks M | index (e.1.castSucc,e.2) < index u}

def sectionNo (M : Matching n) (u : Label n) :=
  (earlier M u).ncard + if u.2 then 1 else 0

def piece (M : Matching n) (u : Label n) :=
  2 * sectionNo M u + if primary M u then 0 else 1

def Sections : Prop :=
  ∀ {n : ℕ} (M : Matching n) (u v : Label n),
    sectionNo M u < (breaks M).ncard + 2 ∧
      (index u ≤ index v → sectionNo M u ≤ sectionNo M v ∧
        (sectionNo M u = sectionNo M v → follows M u v))

structure Blocks (M : Matching n) (b : ℕ) where
  key : Label n → Fin b
  sign : Fin b → Bool
  mono : ∀ u v, index u < index v → key u ≤ key v
  same : ∀ u v, key u = key v → u.2 = v.2 ∧ (primary M u ↔ primary M v)
  order : ∀ u v, key u = key v → index u < index v →
    oriented (sign (key u)) (index (M.mate u)) (index (M.mate v))

def Pieces : Prop :=
  ∀ {n k : ℕ} (M : Matching n), (breaks M).ncard ≤ k →
    ∃ B : Blocks M (2 * (k+2)), ∀ u, (B.key u).val = piece M u

end GroupOptimization.GeneralDeltaIP.Mates
