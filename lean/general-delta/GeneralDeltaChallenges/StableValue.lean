import GeneralDeltaChallenges.Shortlist
import GeneralDeltaChallenges.StableBranch
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Max

/-! # Maximum weight and the value of one branch -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Stable

open Finset Matrix
open scoped Classical

open GroupSFM.Machine GroupConstrainedIP

variable {V : Type} {m : ℕ} (G : Graph V) (A : Finset V) (w : V → ℤ)

def alpha : ℤ :=
  let U := A.powerset.filter (Independent G)
  (U.image fun S ↦ ∑ i ∈ S, w i).max' (by
    have empty : Independent G ∅ := fun _ h ↦ (notMem_empty _ h).elim
    exact ⟨_, mem_image.mpr ⟨∅, by simp [U, empty], rfl⟩⟩)

def Optimum (S : Finset V) : Prop :=
  S ⊆ A ∧ Independent G S ∧ (∑ i ∈ S, w i) = alpha G A w

def enabled (a : Cut V) : Prop := a.ready ∧ Independent G a.chosen

def rest (a : Cut V) := remainder G A a.block a.chosen

def credit (a : Cut V) :=
  if enabled G a then (∑ i ∈ a.chosen, w i) + alpha G (rest G A a) w else 0

def BranchMaximum : Prop :=
  ∀ {V : Type} {m : ℕ} (G : Graph V) (A : Finset V) (w : V → ℤ) (a : Fin m → Cut V),
    Shortlist G A w a →
    (∀ j, credit G A w (a j) ≤ alpha G A w) ∧
    ((¬ ∃ j, (a j).ready) → 2 * alpha G A w = ∑ i ∈ A, w i) ∧
    ((∃ j, (a j).ready) → ∃ j, enabled G (a j) ∧ credit G A w (a j) = alpha G A w)

def ValueAt (r : ℕ) : Prop :=
  ∃ (q : ICode) (d e : ℕ),
    ∀ {n : ℕ} (G : Graph (Fin n)) (A : Finset (Fin n)) (w : Fin n → ℤ),
      Pack G A r → let x := input G A w
      Runs q d e (Gain.cost x) x fun out ↦ out = .rat (alpha G A w)

def OrdinaryValue : Prop := ∀ r, ValueAt r

def Ordinary : Prop :=
  ∀ r : ℕ, ∃ (q : ICode) (d e : ℕ),
    ∀ {n : ℕ} (G : Graph (Fin n)) (A : Finset (Fin n)) (w : Fin n → ℤ),
      Pack G A r → let x := input G A w
      Runs q d e (Gain.cost x) x fun out ↦
        ∃ S, Optimum G A w S ∧ out = (Numbering.fin n).bits S

end GroupOptimization.GeneralDeltaIP.Stable
