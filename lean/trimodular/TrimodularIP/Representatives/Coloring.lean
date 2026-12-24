import TrimodularIP.Representatives.Descent
import TrimodularIP.Representatives.CircuitLifts
import TrimodularIP.Sites.Orthogonal

/-! # Internal colors, Lemma 4.3(a)

The internal positions are a finite subset of the original coordinates.
All projected spaces are padded with zeros. A coloring is defined everywhere,
but only its restriction to the internal positions is used.
-/

set_option autoImplicit false
noncomputable section

namespace GroupOptimization.TrimodularIP.Representatives

open Matrix Finset Function Circuits Sites
open scoped Classical

variable {ι : Type} [Fintype ι] {V : Submodule ℝ (ι → ℝ)}
  {I : Finset ι} {p : ℕ} {r q : ι → ℤ}

def indicatorRow (I : Finset ι) : ι → ℤ := fun i ↦ if i ∈ I then 1 else 0

theorem indicator_dot (I : Finset ι) (q : ι → ℤ) :
    indicatorRow I ⬝ᵥ q = ∑ i ∈ I, q i := by
  simp [indicatorRow, dotProduct, ite_mul]

def gain (I : Finset ι) (r : ι → ℤ) := indicatorRow I + r

/-- The two standing coloring hypotheses, including the exterior support of r. -/
structure ColoringSetup (V : Submodule ℝ (ι → ℝ)) (I : Finset ι)
    (p : ℕ) (r : ι → ℤ) : Prop where
  unit : UnitSpace V
  modulus : p = 2 ∨ p = 3
  exterior : ∀ i ∈ I, r i = 0
  bound : ∀ q, Circuit V q → |gain I r ⬝ᵥ q| ≤ 3
  positive : ∃ x ∈ V, 0 ≤ x ∧ support x = (I : Set ι)
  neutral : ∀ q, realVec q ∈ inside V I → (p : ℤ) ∣ gain I r ⬝ᵥ q

def part (I : Finset ι) (c : ι → Fin p) (a : Fin p) := I.filter fun i ↦ c i = a

def Valid (V : Submodule ℝ (ι → ℝ)) (I : Finset ι) (c : ι → Fin p) : Prop :=
  ∀ q, Circuit (inside V I) q → 0 ≤ q → ∀ a, ∑ i ∈ part I c a, q i = 1

namespace ColoringSetup

variable (s : ColoringSetup V I p r)
include s

theorem pos : 0 < p := by have := s.modulus; omega

theorem internal (hq : realVec q ∈ inside V I) :
    gain I r ⬝ᵥ q = ∑ i ∈ I, q i := by
  have hs : support q ⊆ (I : Set ι) := by simpa using (mem_inside.mp hq).2
  have he := dot_hide (S := I) s.exterior q
  rw [hide_eq_zero.mpr hs, dotProduct_zero] at he
  rw [gain, add_dotProduct, indicator_dot, ← he, add_zero]

theorem size (hq : Circuit (inside V I) q) (hn : 0 ≤ q) :
    ∑ i ∈ I, q i = (p : ℤ) := by
  have he := s.internal hq.elementary.mem
  have hd := s.neutral _ hq.elementary.mem
  have hb := abs_le.mp (s.bound _ (circuit_inside hq))
  have hp := s.modulus
  have hpos : 0 < ∑ i ∈ I, q i := by
    obtain ⟨i, hi⟩ := exists_coord hq.elementary.ne
    exact sum_pos' (fun j _ ↦ hn j)
      ⟨i, (mem_inside.mp hq.elementary.mem).2 hi, lt_of_le_of_ne (hn i)
        (Ne.symm (by simpa using hi : q i ≠ 0))⟩
  rcases hp with rfl | rfl <;> norm_num at hd ⊢ <;> omega

/-- Each internal position lies on a positive internal circuit. -/
theorem through {i : ι} (hi : i ∈ I) :
    ∃ q, Circuit (inside V I) q ∧ 0 ≤ q ∧ q i = 1 := by
  obtain ⟨x, hx, hn, hs⟩ := s.positive
  have hx' : x ∈ inside V I := mem_inside.mpr ⟨hx, hs.subset⟩
  have hi' : i ∈ support x := hs.symm ▸ (show i ∈ (I : Set ι) from hi)
  obtain ⟨q, hq, hc, hne⟩ := conformalAt (unit_inside s.unit I).stable hx' hi'
  have hn' := nonneg_of_conforms hn hc
  have hu := abs_le.mp (s.unit.unit _ (circuit_inside hq) i)
  exact ⟨q, hq, hn', by have : 0 ≤ q i := hn' i; omega⟩

/-- Lemma 4.3(a), existence, by splitting the integral internal row. -/
theorem exists_valid : ∃ c : ι → Fin p, Valid V I c := by
  let K := inside V I
  let a := (p : ℝ)⁻¹ • marks I
  have hp : (p : ℝ) ≠ 0 := by exact_mod_cast s.pos.ne'
  have eval (x : ι → ℝ) : (∑ i ∈ I, x i) = (p : ℝ) * (a ⬝ᵥ x) := by
    rw [smul_dotProduct, smul_eq_mul, marks_dot, mul_inv_cancel_left₀ hp]
  have ha : IntegralOn K a := by
    intro q hq
    obtain ⟨t, ht⟩ := s.neutral _ hq
    rw [s.internal hq] at ht
    refine ⟨t, mul_left_cancel₀ hp ?_⟩
    rw [← eval]
    simp [← Int.cast_sum, ht]
  have hk := unit_inside s.unit I
  obtain ⟨C, hc, hd, hu, he⟩ := split_mark_sum hk hk.dual ha I p s.pos (fun x _ ↦ eval x)
  choose f hf using hu
  let c := fun i ↦ if h : i ∈ I then f i h else (⟨0, s.pos⟩ : Fin p)
  have eq (j : Fin p) : part I c j = C j := by
    ext i
    rw [part, mem_filter]
    constructor
    · rintro ⟨hi, rfl⟩
      simpa [c, hi] using hf i hi
    · intro hij
      have hi := hc j hij
      refine ⟨hi, ?_⟩
      by_contra h
      exact disjoint_left.mp (hd _ _ h) (by simpa [c, hi] using hf i hi) hij
  refine ⟨c, fun q hq hn j ↦ ?_⟩
  rw [eq]
  have hv := eval (realVec q)
  rw [← he j _ hq.elementary.mem] at hv
  have hz : ∑ i ∈ I, q i = (p : ℤ) * ∑ i ∈ C j, q i := by
    simp only [realVec_apply] at hv
    exact_mod_cast hv
  rw [s.size hq hn] at hz
  exact mul_left_cancel₀ (by exact_mod_cast s.pos.ne' : (p : ℤ) ≠ 0)
    (hz.symm.trans (mul_one _).symm)

end ColoringSetup

end GroupOptimization.TrimodularIP.Representatives
