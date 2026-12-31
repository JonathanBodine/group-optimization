import GeneralDeltaChallenges.ClauseBonus

/-! # Data for the reduction of signed binary constraints to labelled stable sets -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Stable

open Finset Matrix
open scoped Classical

namespace Clause

open GroupSFM GroupSFM.Machine GroupConstrainedIP

variable {V : Type}

def System.relation (C : System V) : Graph (Literal V) :=
  ⟨C.ban,fun _ _ h ↦ C.symm h⟩

def allowed (C : System V) [Fintype V] : Finset (Literal V) :=
  univ.filter C.allowed

def points (n : ℕ) :=
  let L := Numbering.fin n
  L.sum (L.prod L.node)

variable {n : ℕ}

def input (C : System (Fin n)) (w : Fin n → ℤ) (L : Labelling.{0} n) :=
  let R := (Numbering.fin n).node
  Value.pair (.pair (.idx 1) (.rat 1))
    (.pair (.pair (R.bits (allowed C)) (R.graph C.relation)) (.pair (.integerVector w) L.input))

def labels (L : Labelling.{0} n) : Labelling.{0} (points n).n where
  m := L.m
  G := L.G
  add := L.add
  e := L.e
  γ i := label L.γ ((points n).e i)
  r := L.r

def prices (w : Fin n → ℤ) (i : Fin (points n).n) :=
  reward w ((points n).e i)

def feasible (C : System (Fin n)) (L : Labelling.{0} n) (b : Fin n → Bool) :=
  Fits C b ∧ value L.γ b = L.r

def answer (C : System (Fin n)) (w : Fin n → ℤ) (L : Labelling.{0} n)
    (a : Reply (Fin n)) :=
  let b := fun i ↦ decide (i ∈ a.chosen)
  (a.ok → feasible C L b) ∧
    ∀ d, feasible C L d → a.ok ∧ value w d ≤ value w b

def Pricing : Prop :=
  ∀ g r : ℕ, ∃ (q : ICode) (d e : ℕ),
    ∀ {n : ℕ} (C : System (Fin n)) (w : Fin n → ℤ) (L : Labelling.{0} n),
      L.m ≤ g → Packing C r →
      let x := input C w L
      Runs q d e (Gain.cost x) x fun out ↦
        ∃ a, answer C w L a ∧ out = a.encode (Numbering.fin n)

end Clause

end GroupOptimization.GeneralDeltaIP.Stable
