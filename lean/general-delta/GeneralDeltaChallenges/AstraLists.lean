import GeneralDeltaChallenges.Paper6Stable

/-! # Theorem 15.3. Simultaneous lists and optimization with explicit tables -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Astra.StableSets

open scoped Classical

open Finset PolyHit

open GroupSFM GroupSFM.Machine GroupConstrainedIP Stable Paper.S6

/-- Each row gives a support R, an assignment Y on R, and the
corresponding table entry γ. Take the disjoint union of the row lists
of the input terms, with one row per assignment in each truth table. -/
structure Target (n b : ℕ) where
  L : Labelling.{0} b
  R : Fin b → Finset (Fin n)
  Y : Fin b → Finset (Fin n)

namespace Target

variable {n b : ℕ} (T : Target n b)

def data := Value.pair T.L.input (.vec b fun i ↦ .pair
    ((Numbering.fin n).bits (T.R i)) ((Numbering.fin n).bits (T.Y i)))

def onRow (S : Finset (Fin n)) (i : Fin b) :=
  ∀ j : Fin n, j ∈ T.R i → (j ∈ S ↔ j ∈ T.Y i)

def term (i : Fin b) (S : Finset (Fin n)) :=
  if T.onRow S i then T.L.γ i else 0

def hit (S : Finset (Fin n)) := (∑ i, T.term i S) = T.L.r

def good (G : Stable.Graph (Fin n)) (w : Fin n → ℤ) (v : Value) :=
  (v = noResult ∧ ¬∃ S, Independent G S ∧ T.hit S) ∨
  ∃ S, v = withResult ((Numbering.fin n).bits S) ∧ Independent G S ∧ T.hit S ∧
    ∀ Y, Independent G Y → T.hit Y → ∑ i ∈ Y, w i ≤ ∑ i ∈ S, w i

end Target

def Lists : Prop :=
  StableLists ∧
  ∀ g d k : ℕ, ∃ (q : ICode) (u e : ℕ),
    ∀ {n b : ℕ} (G : Stable.Graph (Fin n)) (w : Fin n → ℤ) (T : Target n b),
      Pack G univ k → T.L.m ≤ g → (∀ i, (T.R i).card ≤ d) →
      Runs q u e (n + b) (.pair (Stable.input G univ w) T.data) (T.good G w)

end GroupOptimization.GeneralDeltaIP.Astra.StableSets
