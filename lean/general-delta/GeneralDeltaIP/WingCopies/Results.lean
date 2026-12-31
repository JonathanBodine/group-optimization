import GeneralDeltaIP.WingCopies.Circuit

/-! # Arbitrary column copies preserve the wing representation

Keep the sites, polarity and links, pulling ownership back along the
column map. A copied circuit with zero export meets every export
condition directly. Otherwise it descends to an original circuit.
-/

namespace GroupOptimization.GeneralDeltaIP.Flow

open Finset Matrix WingCopies
open scoped Classical

theorem Wings.copies {N n h r : ℕ} {I : Type} {M : Matrix (Fin h) (Fin N) ℤ}
    {P : Matrix (Fin r) (Fin N) ℤ} (D : Wings I M P) (π : Fin n → Fin N) :
    ∃ E : Wings I (M.submatrix id π) (P.submatrix id π), E.links = D.links := by
  refine ⟨{
    owner := D.owner ∘ π
    sites := D.sites
    polarity := D.polarity
    links := D.links
    tu := D.tu.submatrix _ _
    privateRows := ?_
    arity := D.arity
    signs := D.signs
    exports := ?_ }, rfl⟩
  · intro x ker b
    rw [reading] at ker
    rw [reading, portion_merge]
    exact D.privateRows _ ker b
  intro b z circ owned
  by_cases zero : P.submatrix id π *ᵥ z = 0
  · simp [zero, OnSites, Allowed, mass]
  have source := circuit circ zero
  rw [reading]
  exact D.exports b _ source (part owned)

end GroupOptimization.GeneralDeltaIP.Flow
