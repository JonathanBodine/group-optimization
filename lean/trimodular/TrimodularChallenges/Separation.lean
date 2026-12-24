module

public import TrimodularChallenges.Main

/-! # Lemma 3.1 · Fixed-margin separation for a projected rational LP -/

@[expose] public section
noncomputable section

namespace GroupOptimization.TrimodularIP

open IP Matrix GroupConstrainedIP GroupSFM.Machine

/-- The right-hand side is entry zero of each row. The list of projection
indices may be empty. Data shared with the decision routine may include
the LP. Neither the set S nor the answer predicate is a machine argument. -/
structure SeparationCase where
  k : ℕ
  n : ℕ
  m : ℕ
  row : Fin m → Fractions (n+1)
  coord : Fin k → Fin n
  data : Value
  S : Set (Fin k → ℝ)
  accept : Value → Prop

namespace SeparationCase

variable (P : SeparationCase)

def region : Set (Fin P.k → ℝ) :=
  {w | ∃ x : Fin P.n → ℝ,
    (∀ i, ∑ j : Fin P.n, ((P.row i).val j.succ : ℝ) * x j ≤ ((P.row i).val 0 : ℝ)) ∧
    w = x ∘ P.coord}

def input := Value.pair (.pair (.pair (.idx 1) (.rat 1)) P.data)
  (.pair (.idx P.n) (.pair (.vec P.m fun i ↦ .fractions (P.row i))
    (.vec P.k fun j ↦ .idx (P.coord j).val)))

def query (u : Fractions P.k) :=
  Value.pair (.pair (.pair (.idx 1) (.rat 1)) P.data) (.fractions u)

def reply (u : Fractions P.k) (out : Value) : Prop :=
  (∃ a, out = withResult a ∧ P.accept a) ∨
  ∃ b : Fin P.k → ℚ, out = .pair (.bit false) (.rats b) ∧
    (∀ j, |(b j : ℝ)| ≤ 1) ∧
    ∀ w ∈ P.S, 1/2 ≤ ∑ j, (b j : ℝ) * (w j - (u.val j : ℝ))

end SeparationCase

/-- One algorithm must work uniformly for a whole family of displays
and hidden sets given one uniform routine for all rational queries.
The condition on a separator is vacuous for an empty target. -/
def FixedMarginSeparation : Prop :=
  ∀ {Ω : Type} (F : Ω → SeparationCase),
    (∀ i, ∀ w ∈ (F i).region, ∀ j, 0 ≤ w j ∧ w j ≤ 1) →
    (∀ i, (F i).S ⊆ (F i).region) →
    (∃ (oracle : ICode) (d e : ℕ), ∀ i (u : Fractions (F i).k),
      (fun j ↦ (u.val j : ℝ)) ∈ (F i).region →
      let x := (F i).query u
      Runs oracle d e (x.words + x.width) x ((F i).reply u)) →
    ∃ (program : ICode) (d e : ℕ), ∀ i,
      let x := (F i).input
      Runs program d e (x.words + x.width) x (fun out ↦
        (∃ a, out = withResult a ∧ (F i).accept a) ∨ (out = noResult ∧ (F i).S = ∅))

end GroupOptimization.TrimodularIP
