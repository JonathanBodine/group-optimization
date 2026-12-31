import GeneralDeltaIP.TracePacking.Results
import GeneralDeltaIP.DisplayPacking.Results
import GeneralDeltaIP.CrossWitness.Results

/-!
# Charging the two classes counted at a region

For the crossing class only three coordinates are needed, regardless
of how many columns the two sides share in the original notation.
-/

namespace GroupOptimization.GeneralDeltaIP.Packing

open Gain Matrix Finset
open scoped Classical

variable {N h n e k : ℕ} {T : Matrix (Fin h) (Fin N) ℤ}
  {E : Matrix (Fin e) (Fin n) ℤ} {π : Fin N → Fin n} {F B : Finset (Fin N)}
  {ι : Type} [Fintype ι] {f : ι → Fin N → ℤ} {g : ι → Fin n → ℝ} {w : ι → ℝ}

theorem region_bound {R : Finset (Finset (Fin N))} (c : Coupled T E π)
    (circ : ∀ i, PositiveCircuit T F (f i)) (ker : ∀ i, realMatrix E *ᵥ g i = 0)
    (proj : ∀ i, g i ∘ π = realGain (f i)) (nn : ∀ i, 0 ≤ w i)
    (load : ∀ j, (∑ i, if g i j = 0 then 0 else w i) ≤ 2 * ((k : ℝ) + 1))
    {J : Finset (Fin n)} (size : J.card ≤ 3) (sep : Separated T E π B J)
    {b : ℕ} (localBound : LimitedLoad (LocalCircuit T E π F R B) (2 * ((k : ℝ) + 1)) b) :
    (∑ i ∈ univ.filter (fun i ↦ Crosses (active π (g i)) B ∨ Central R B (active π (g i))), w i)
      ≤ 3 * (2 * ((k : ℝ) + 1)) + (b : ℝ) := by
  let X := fun i ↦ Crosses (active π (g i)) B
  let C := fun i ↦ Central R B (active π (g i))
  have outer := trace_charge nn load J (univ.filter X) (fun i hi ↦
    crossWitness _ _ _ _ _ _ sep _ _ (circ i) (ker i) (proj i) (mem_filter.mp hi).2)
  have inner := localBound.restrict nn
    (fun i ↦ c.unit_lift (circ i) (ker i) (proj i)) load (univ.filter C)
    (fun i hi ↦ ⟨ker i,(mem_filter.mp hi).2,f i,circ i,proj i⟩)
  exact (mass_union nn X C).trans (add_le_add (outer.trans
    (mul_le_mul_of_nonneg_right (by exact_mod_cast size) (by positivity))) inner)

end GroupOptimization.GeneralDeltaIP.Packing
