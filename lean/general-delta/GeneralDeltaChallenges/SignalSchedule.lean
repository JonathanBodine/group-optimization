import GeneralDeltaChallenges.SignalCollect

/-! # Schedules of increments and column readings -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Signal

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Border Timed

variable {I J K L R C S T E F V W : Type} {P : Data R C S T}
    {a b k m n r s t h d l : ℕ}

abbrev Offset (R T : Type) := Bits R → Bits T → Bits R

abbrev Rule (R T : Type) := Bits R → Bits T → Bits R → Bits R → Prop

structure Schedule (R C I J : Type) where
  row : I → R
  col : J → C
  time : I → ℤ
  test : J → ℤ

def atTest (M : Schedule R C I J) (w : Bits I) (j : J) : Bits I :=
  fun i ↦ if M.test j ≤ M.time i then w i else 0

def value [Fintype R] [Fintype T] (P : Data R C S T) (o : Offset R T)
    (x : Bits R) (z : Bits T) (a : Bits R) (c : C) :=
  evaluate P.base x c + (z ⬝ᵥ P.feed c) + evaluate P.jump (a + o x z) c

def runs [Fintype I] [Fintype R] [Fintype T] (P : Data R C S T) (o : Offset R T)
    (M : Schedule R C I J) (x : Bits R) (z : Bits T) (a b : Bits R) (w : Bits I) :=
  b = a + collect M.row w ∧
    ∀ j, value P o x z (a + collect M.row (atTest M w j)) (M.col j) = 0

/-- A schedule realizes the specified relation, with no ambiguity in its internal
increments given the totals, external parameters, and both boundary states.
A true flag requires that at least one increment was used. -/
def realizes [Fintype R] [Fintype T] (P : Data R C S T) (o : Offset R T)
    (F : Rule R T) (flag : Bool) :=
  ∃ (I J : Type) (_ : Fintype I) (_ : Fintype J) (M : Schedule R C I J),
    (flag = true → Nonempty I) ∧
    (∀ x z a b, F x z a b ↔ ∃ w, runs P o M x z a b w) ∧
    ∀ x z a b u v, runs P o M x z a b u → runs P o M x z a b v → u = v

def finish (o : Offset R T) (F : Rule R T) (x : Bits R) (z : Bits T) :=
  F x z (o x z) (o x z + x)

def solution [Fintype R] [Fintype T] (P : Data R C S T) (o : Offset R T) (F : Rule R T) :=
  (∀ z, ∃ x, finish o F x z ∧ evaluate P.out x = 0) ∧
    ∀ x y, finish o F x 0 → finish o F y 0 → x = y

def ReadTest : Prop :=
  ∀ {R C S T I J : Type} [Fintype I] [Fintype R] [Fintype T]
    (P : Data R C S T) (M : Schedule R C I J) (w : Bits I) (j : J),
    evaluate (table P M.row M.col M.time M.test).entry w j =
      evaluate P.base (collect M.row w) (M.col j) +
      evaluate P.jump (collect M.row (atTest M w j)) (M.col j)

def Closed : Prop :=
  ∀ {R C S T I J : Type} [Fintype I] [Fintype R] [Fintype T]
    (P : Data R C S T) (o : Offset R T) (M : Schedule R C I J)
    (x : Bits R) (z : Bits T) (w : Bits I),
    runs P o M x z (o x z) (o x z + x) w ↔
      x = collect M.row w ∧ ∀ j,
        evaluate (table P M.row M.col M.time M.test).entry w j = z ⬝ᵥ P.feed (M.col j)

def Forbidden : Prop :=
  ∀ {R C S T : Type} [Fintype R] [Fintype T] (P : Data R C S T)
    (o : Offset R T) (F : Rule R T), admissible P → realizes P o F true → ¬solution P o F

end GroupOptimization.GeneralDeltaIP.Signal
