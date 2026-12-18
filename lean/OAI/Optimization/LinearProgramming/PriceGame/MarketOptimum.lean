import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.SimpRw

/-! Integral allocations for the balanced-price network in Section 4. Each row is an
expert's flow on its incident arcs. The `none` column is its outside-option arc. -/

namespace OAI
namespace Optimization
namespace LinearProgramming
namespace PriceGame
namespace Market
namespace Optimum

open scoped BigOperators

variable {E G : Type*} [Fintype E] [Fintype G]

/-- Multiplying a column by the expert signs yields its outgoing-minus-incoming balance. -/
def sign (positive : E → Bool) (e : E) : ℚ := if positive e then 1 else -1

/-- The outside option has a zero-weight arc. -/
def arcWeight (c : E → G → ℚ) (e : E) : Option G → ℚ
  | none => 0
  | some i => c e i

/-- Conservation at experts and real goods, with zero flow on unavailable arcs. -/
structure Feasible (positive : E → Bool) (units : E → ℕ) (accepts : E → G → Prop)
    (f : E → Option G → ℕ) : Prop where
  row : ∀ e, ∑ o, f e o = units e
  unavailable : ∀ e i, ¬ accepts e i → f e (some i) = 0
  good : ∀ i, ∑ e, sign positive e * (f e (some i) : ℚ) = 0

/-- The total weight of the integral flow. -/
def value (c : E → G → ℚ) (f : E → Option G → ℕ) : ℚ :=
  ∑ e, ∑ o, arcWeight c e o * (f e o : ℚ)

theorem Feasible.entry_le {positive : E → Bool} {units : E → ℕ} {accepts : E → G → Prop}
    {f : E → Option G → ℕ} (hf : Feasible positive units accepts f) (e : E) (o : Option G) :
    f e o ≤ units e := by
  rw [← hf.row e]
  exact Finset.single_le_sum (fun i _ => Nat.zero_le (f e i)) (Finset.mem_univ o)

/-- An integral residual change obeys reverse capacities and preserves all balances. -/
structure Circulation (positive : E → Bool) (accepts : E → G → Prop)
    (f : E → Option G → ℕ) (z : E → Option G → ℤ) : Prop where
  capacity : ∀ e o, 0 ≤ (f e o : ℤ) + z e o
  unavailable : ∀ e i, ¬ accepts e i → z e (some i) = 0
  row : ∀ e, ∑ o, z e o = 0
  good : ∀ i, ∑ e, sign positive e * (z e (some i) : ℚ) = 0

/-- Push an integral change through the residual network. -/
def perturb (f : E → Option G → ℕ) (z : E → Option G → ℤ) (e : E) (o : Option G) : ℕ :=
  ((f e o : ℤ) + z e o).toNat

theorem Circulation.cast_perturb {positive : E → Bool} {accepts : E → G → Prop}
    {f : E → Option G → ℕ} {z : E → Option G → ℤ} (hz : Circulation positive accepts f z)
    (e : E) (o : Option G) : (perturb f z e o : ℤ) = (f e o : ℤ) + z e o :=
  Int.toNat_of_nonneg (hz.capacity e o)

theorem Circulation.ratCast_perturb {positive : E → Bool} {accepts : E → G → Prop}
    {f : E → Option G → ℕ} {z : E → Option G → ℤ} (hz : Circulation positive accepts f z)
    (e : E) (o : Option G) : (perturb f z e o : ℚ) = (f e o : ℚ) + (z e o : ℚ) := by
  exact_mod_cast congrArg (fun t : ℤ => (t : ℚ)) (hz.cast_perturb e o)

theorem Circulation.feasible_perturb {positive : E → Bool} {units : E → ℕ}
    {accepts : E → G → Prop} {f : E → Option G → ℕ} {z : E → Option G → ℤ}
    (hz : Circulation positive accepts f z) (hf : Feasible positive units accepts f) :
    Feasible positive units accepts (perturb f z) := by
  refine ⟨?_, ?_, ?_⟩
  · intro e
    have heq : ∑ o, (perturb f z e o : ℤ) = (units e : ℤ) := by
      simp_rw [hz.cast_perturb]
      rw [Finset.sum_add_distrib, hz.row e, add_zero]
      exact_mod_cast hf.row e
    exact_mod_cast heq
  · intro e i hi
    simp [perturb, hf.unavailable e i hi, hz.unavailable e i hi]
  · intro i
    simp_rw [hz.ratCast_perturb, mul_add]
    rw [Finset.sum_add_distrib, hf.good i, hz.good i, add_zero]

theorem Circulation.value_perturb {positive : E → Bool} {accepts : E → G → Prop}
    {f : E → Option G → ℕ} {z : E → Option G → ℤ} (hz : Circulation positive accepts f z)
    (c : E → G → ℚ) :
    value c (perturb f z) = value c f + ∑ e, ∑ o, arcWeight c e o * (z e o : ℚ) := by
  simp only [value, hz.ratCast_perturb, mul_add, Finset.sum_add_distrib]

/-- An optimum admits no positive-weight capacity-respecting residual circulation. -/
theorem residual_nonpositive {positive : E → Bool} {units : E → ℕ} {accepts : E → G → Prop}
    {f : E → Option G → ℕ} (hf : Feasible positive units accepts f) (c : E → G → ℚ)
    (hmax : ∀ f', Feasible positive units accepts f' → value c f' ≤ value c f)
    {z : E → Option G → ℤ} (hz : Circulation positive accepts f z) :
    ∑ e, ∑ o, arcWeight c e o * (z e o : ℚ) ≤ 0 := by
  have h := hmax _ (hz.feasible_perturb hf)
  rwa [hz.value_perturb, add_le_iff_nonpos_right] at h

end Optimum
end Market
end PriceGame
end LinearProgramming
end Optimization
end OAI
