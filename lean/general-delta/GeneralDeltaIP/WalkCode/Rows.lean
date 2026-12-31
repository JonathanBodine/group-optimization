import GeneralDeltaIP.NumberLP.Results
import GeneralDeltaIP.CoreCode.Blocks

/-! # Rectangular storage for the parity program -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Stable.WalkLP

open Finset
open scoped Classical

open GroupSFM GroupSFM.Machine GroupConstrainedIP TrimodularIP.Margin

def vertices (n : ℕ) := Numbering.fin n
def states (n : ℕ) := (vertices n).node
def trips (n : ℕ) := (vertices n).prod ((states n).prod (states n))
def places (n : ℕ) := (vertices n).prod (states n)
def rows (n : ℕ) := (vertices n).sum (trips n)
def columns (n : ℕ) := (vertices n).sum (places n)

variable {Ω : Type} {E : Env Ω} {n : Ω → ℕ}
    {G : ∀ i, Graph (Fin (n i))} {A : ∀ i, Finset (Fin (n i))}
    {w : ∀ i, Fin (n i) → ℤ}

theorem statesCount (h : SP E (fun i ↦ .idx (n i))) :
    SP E (fun i ↦ .idx (states (n i)).n) :=
  h.mul (Run.const E 2)

theorem tripsCount (h : SP E (fun i ↦ .idx (n i))) :
    SP E (fun i ↦ .idx (trips (n i)).n) :=
  h.mul ((statesCount h).mul (statesCount h))

theorem placesCount (h : SP E (fun i ↦ .idx (n i))) :
    SP E (fun i ↦ .idx (places (n i)).n) :=
  h.mul (statesCount h)

theorem unitCode {I : Ω → Type} (L : ∀ i, Numbering (I i)) {x y : ∀ i, I i}
    (hx : SP E (fun i ↦ (L i).key (x i))) (hy : SP E (fun i ↦ (L i).key (y i))) :
    SP E (fun i ↦ .rat (unit (x i) (y i))) := by
  have eq := (hx.eqFin hy).iff (B := fun i ↦ x i = y i) fun i ↦ (L i).e.symm.injective.eq_iff
  exact (eq.ite (Run.oneQ E) (Run.zeroQ E)).congr fun i ↦ by by_cases h : x i = y i <;> simp [unit,h]

end GroupOptimization.GeneralDeltaIP.Stable.WalkLP
