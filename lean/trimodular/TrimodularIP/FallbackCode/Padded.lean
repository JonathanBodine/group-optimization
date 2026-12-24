import TrimodularIP.FallbackCode.Charge
import TrimodularIP.FallbackCode.Prices
import TrimodularIP.FallbackCode.Transport
import TrimodularIP.RepresentativeCode.Contract

/-! # Congruence and weighted cost before and after padding -/

set_option autoImplicit false
noncomputable section
namespace GroupOptimization.TrimodularIP.FallbackCode

open Matrix Circuits GroupSFM GroupSFM.Machine GroupConstrainedIP Certificates IP Polyhedra Margin
open UnitBox TrimodularIP.Positive Finset Function
open scoped Classical

open Representatives Sites
variable {m n K : ℕ} {X : UnitBox (Fin m) n} {v u : Point n} {B : Mat ℤ n n}
    {D : Matrix (X.Tight v) (Fin n) ℤ} {H z r : Vec ℤ n} {p : ℤ}
    {x c : Fractions m} {a : Vec ℤ m}

theorem positions_at (hx : liftQ x.val = realMat (Pad.matrix D) *ᵥ coordinatesOf B v u) :
    liftQ x.val ∘ Subtype.val = realMat D *ᵥ coordinatesOf B v u := by
  rw [hx]
  ext j
  exact Pad.same j D _

theorem positions_nn (h : X.Coordinates v B D z p) (hu : X.Feasible u)
    (hx : liftQ x.val = realMat (Pad.matrix D) *ᵥ coordinatesOf B v u) :
    0 ≤ liftQ x.val := by
  intro i
  rw [hx]
  by_cases e : X.slack v i = 0 ∨ X.slack v i = 1
  · exact ((h.bounds hu).1 ⟨i,e⟩).trans_eq (Pad.same ⟨i,e⟩ D _).symm
  exact (extra_zero e _).symm.le

theorem prices_at (hc : 0 ≤ liftQ c.val ∘ (Subtype.val : X.Tight v → Fin m)) :
    liftQ (positive c).val ∘ (Subtype.val : X.Tight v → Fin m) = liftQ c.val ∘ Subtype.val := by
  ext j
  exact (positive_val c j.val).trans (abs_of_nonneg (hc j))

theorem functional_bound (h : X.Coordinates v B D z p)
    (hb : ∀ r, Circuits.Circuit (columns D) (D *ᵥ r) → |H ⬝ᵥ r| ≤ 3) (q)
    (hq : Circuits.Circuit (columns (Pad.matrix D)) q) :
    |functional (Pad.identity h.identity) H ⬝ᵥ q| ≤ 3 := by
  obtain ⟨r,rfl⟩ := ((Pad.identity h.identity).empty (Pad.tu h.tu)).lift hq.elementary.mem
  rw [functional_eval]
  exact hb _ ((padded_circuit h.identity).mp hq)

theorem functional_cover (h : X.Coordinates v B D z p)
    (hc : 0 ≤ liftQ c.val ∘ (Subtype.val : X.Tight v → Fin m))
    (hp : ∀ r, PositionRay D r → ¬ p ∣ H ⬝ᵥ r →
      1 ≤ (liftQ c.val ∘ Subtype.val) ⬝ᵥ realVec (D *ᵥ r)) :
    Covers (columns (Pad.matrix D)) p.natAbs (functional (Pad.identity h.identity) H)
      (liftQ (positive c).val) 1 := by
  intro q hq hn hh
  obtain ⟨r,rfl⟩ := ((Pad.identity h.identity).empty (Pad.tu h.tu)).lift hq.elementary.mem
  rw [functional_eval,Int.natCast_natAbs,abs_of_pos h.denom.1] at hh
  rw [tight_real,prices_at hc]
  exact hp _ ((padded_ray h.identity).mp ⟨hq,hn⟩) hh

theorem tight_congr (h : X.Coordinates v B D z p)
    (ha : ∀ q, realVec q ∈ columns (Pad.matrix D) →
      a ⬝ᵥ q ≡ functional (Pad.identity h.identity) H ⬝ᵥ q [ZMOD p.natAbs]) (y : Vec ℤ n) :
    (a ∘ Subtype.val) ⬝ᵥ (D *ᵥ y) ≡ H ⬝ᵥ y [ZMOD p] := by
  have he := ha (Pad.matrix D *ᵥ y) (by rw [realVec_mulVec]; exact ⟨_,rfl⟩)
  rw [functional_eval,tight_dot,Int.natCast_natAbs,abs_of_pos h.denom.1] at he
  exact he

theorem tight_cost (h : X.Coordinates v B D z p) (hu : X.Feasible u)
    (hx : liftQ x.val = realMat (Pad.matrix D) *ᵥ coordinatesOf B v u)
    (hc : 0 ≤ liftQ c.val ∘ (Subtype.val : X.Tight v → Fin m))
    (hb : 1170 * ((liftQ c.val ∘ Subtype.val) ⬝ᵥ
      (realMat D *ᵥ coordinatesOf B v u)) ≤ (K : ℝ))
    (ha : cost (realVec a) (liftQ x.val) ≤ 1170 * (liftQ (positive c).val ⬝ᵥ liftQ x.val)) :
    cost (realVec (a ∘ Subtype.val)) (realMat D *ᵥ coordinatesOf B v u) ≤ (K : ℝ) := by
  have hl := (SupportCode.restrict_cost (X := X) (v := v) (realVec a)
    (positions_nn h hu hx)).trans ha
  rw [positions_at hx,hx,SupportCode.padded_eval,prices_at hc] at hl
  exact hl.trans hb

end GroupOptimization.TrimodularIP.FallbackCode
