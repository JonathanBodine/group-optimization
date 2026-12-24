import TrimodularIP.Algorithm.Recover
import TrimodularIP.SearchCode.ChartCode
import GroupOptimization.RAM.Gram

/-!
# Recovering a rational query point from its slack vector
-/

noncomputable section

namespace GroupOptimization.TrimodularIP.UnitBox

open Matrix Circuits Polyhedra IP GroupConstrainedIP GroupSFM GroupSFM.Machine Finset Margin Certificates
open scoped Classical



variable {m n : ℕ} {X : UnitBox (Fin m) n} {x : Point n} {s : Query m}

/-- The Gram left inverse is well-defined by full column rank. -/
def fromSlacks (X : UnitBox (Fin m) n) (s : Query m) : Query n :=
  let T := overQ X.Q
  ((Tᵀ * T)⁻¹ * Tᵀ) *ᵥ (s - intVec ℚ X.a)

theorem rational_injective (hf : Full X.Q) :
    Function.Injective (overQ X.Q).mulVec :=
  mulVec_injective_iff.mpr ((Distance.integer_independent ℚ X.Q).mpr hf)

theorem fromSlacks_slacks (hf : Full X.Q) (y : Query n) :
    X.fromSlacks (Chart.slacks X y) = y := by
  have hd := Elimination.gram_regular _ (rational_injective hf) n le_rfl
  rw [Elimination.leading_full] at hd
  dsimp only [fromSlacks, Chart.slacks]
  rw [add_sub_cancel_left,mulVec_mulVec,Matrix.mul_assoc,
    nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hd),one_mulVec]

theorem fromSlacks_spec (hf : Full X.Q) (h : X.slack x = liftQ s) :
    liftQ (X.fromSlacks s) = x := by
  obtain ⟨y,hy⟩ := rational_of_slack hf h
  change liftQ y = x at hy
  have e : Chart.slacks X y = s := by
    ext i
    apply Rat.cast_injective (α := ℝ)
    rw [Chart.slacks_eq,hy,h]
    rfl
  rw [← e,fromSlacks_slacks hf,hy]

section

variable {Ω : Type} {E : Env Ω} {m n : Ω → ℕ}
    {X : ∀ i, UnitBox (Fin (m i)) (n i)} {w : ∀ i, Vec ℤ (n i)}
    {s : ∀ i, Query (m i)}

/-- Compute the point on every consistent rational query of the
outer search. The right hand side need not be rounded or integral. -/
theorem fromSlacksCode (hf : ∀ i, Full (X i).Q)
    (h : SP E (fun i ↦ (X i).encoded (w i))) (hs : SP E (fun i ↦ .rats (s i))) :
    SP E (fun i ↦ .rats ((X i).fromSlacks (s i))) := by
  have a : SP E (fun i ↦ .mat (overQ (X i).Q)) := h.fst
  have b : SP E (fun i ↦ .rats (s i - intVec ℚ (X i).a)) := by
    exact hs.len.vector fun D l hj ↦
      ((hs.pull l).entry hj).subQ ((h.snd.fst.pull l).entry hj)
  exact (a.leftInverse h.snd.snd.snd.len (fun i ↦ rational_injective (hf i))).mulVec b

end

end GroupOptimization.TrimodularIP.UnitBox
