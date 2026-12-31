import GeneralDeltaIP.Lattice.Membership
import GroupOptimization.GroupConstrainedIP.Lemmas.StrictModularityAndProximity
import TrimodularIP.Reduction.Working

/-!
# Numbered addition tables

Specialize the indexed table program of Paper II, Lemma 11.1, to the
singleton input group. The output labels are defined on the coordinates
of the square lattice. Composing with the left inverse gives labels on
the original rows without changing the table.
-/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Lattice

open Matrix GroupSFM GroupSFM.Machine GroupConstrainedIP

variable {k m n : ℕ} {C : Matrix (Fin m) (Fin n) ℤ} {H : Matrix (Fin k) (Fin m) ℤ}
  {J : Matrix (Fin n) (Fin n) ℤ} {R : Labelling.{0} n}

theorem isTable_of_quotient {S : Labelling.{0} n} [Subsingleton S.G]
    (h : QuotientLabelling S J R) : IsTable J R := by
  obtain ⟨hm, hs, hz, ht⟩ := h
  have hr (w) : IP.evaluate S.γ w = S.r := Subsingleton.elim _ _
  have he : Set.range (IP.evaluate S.γ) = {S.r} := by
    ext x
    exact ⟨fun _ ↦ Subsingleton.elim _ _, fun _ ↦ ⟨0, Subsingleton.elim _ _⟩⟩
  have hzero : IP.evaluate R.γ 0 = 0 := map_zero (IP.labelHom R.γ)
  refine ⟨by simpa [he] using hm, ?_, hs, fun w ↦ ?_⟩
  · exact ((ht 0).mpr ⟨0, mulVec_zero _, hr _⟩).symm.trans hzero
  · rw [hz]
    exact ⟨fun ⟨v, hv, _⟩ ↦ ⟨v, hv⟩, fun ⟨v, hv⟩ ↦ ⟨v, hv, Subsingleton.elim _ _⟩⟩

/-- The singleton input never leads to a rejection by the quotient program. -/
theorem tableProgram : TableProgram := by
  obtain ⟨q, d, e, run⟩ := integralityAndLabelWithIndex
  refine ⟨q, d, e, ?_⟩
  intro D n S _ J hJ hD
  obtain ⟨t, out, he, hc, ht, hb, reply⟩ := run D n S J hJ hD
  refine ⟨t, out, he, hc, ht, hb, ?_⟩
  rcases reply with ⟨_, hn⟩ | ⟨R, hR, h⟩
  · exact (hn ⟨0, Subsingleton.elim _ _⟩).elim
  · exact ⟨R, hR, isTable_of_quotient h⟩

theorem exists_table (hJ : J.det ≠ 0) : ∃ R, IsTable J R := by
  rcases integralityAndLabel.1 n (TrimodularIP.Short.trivialLabels n) J hJ with hn | ⟨R, hR⟩
  · exact (hn ⟨0, Subsingleton.elim _ _⟩).elim
  · exact ⟨R, isTable_of_quotient hR⟩

namespace Factorization

variable (F : Factorization C)

/-- Evaluate a word by first applying `L`, then reading the numbered group. -/
def readTable (R : Labelling.{0} n) : (Fin m → ℤ) →+ R.G :=
  (IP.labelHom R.γ).comp F.L.mulVecLin.toAddMonoidHom

theorem readTable_eq_zero_iff (hR : IsTable F.J R) (z : Fin m → ℤ) :
    F.readTable R z = 0 ↔ F.groupMap z = 0 := by
  rw [F.groupMap_eq_zero_iff]
  exact hR.2.2.2 _

/-- Keep the table, assigning to label `i` the value of column `i` of `L`.
Translate the prescribed group value by the lower corner of the box. -/
def shifted (R : Labelling.{0} n) (ℓ : Fin m → ℤ) : Labelling.{0} m :=
  ⟨R.m, R.G, R.add, R.e, fun i ↦ IP.evaluate R.γ (F.L.col i), -F.readTable R ℓ⟩

theorem shifted_order (hR : IsTable F.J R) (ℓ : Fin m → ℤ) :
    (F.shifted R ℓ).m = Cap.content Cᵀ :=
  hR.1.trans F.det_eq_content

theorem evaluate_shifted (R : Labelling.{0} n) (ℓ x : Fin m → ℤ) :
    IP.evaluate (F.shifted R ℓ).γ x = F.readTable R x := by
  have he : (F.shifted R ℓ).γ = IP.coordinates (F.readTable R) := by
    funext i
    simp [shifted, IP.coordinates, readTable]
    rfl
  rw [he]
  exact IP.evaluate_coordinates _ _

theorem shifted_iff (hR : IsTable F.J R) (ℓ x : Fin m → ℤ) :
    IP.evaluate (F.shifted R ℓ).γ x = (F.shifted R ℓ).r ↔ F.groupMap (ℓ + x) = 0 := by
  rw [F.evaluate_shifted, ← F.readTable_eq_zero_iff hR, map_add]
  rw [add_comm]
  exact eq_neg_iff_add_eq_zero

/-- The translated constraints that precede replication of the coordinates. -/
theorem shifted_lift_iff (hR : IsTable F.J R) (hH : Cap.Presents H (equations C))
    (ℓ x : Fin m → ℤ) :
    (∃! v : Fin n → ℤ, C *ᵥ v = ℓ + x) ↔
      H *ᵥ x = -(H *ᵥ ℓ) ∧ IP.evaluate (F.shifted R ℓ).γ x = (F.shifted R ℓ).r := by
  rw [F.unique_lift_iff hH, F.shifted_iff hR, mulVec_add, add_comm (H *ᵥ ℓ),
    eq_neg_iff_add_eq_zero]

end Factorization

end GroupOptimization.GeneralDeltaIP.Lattice
