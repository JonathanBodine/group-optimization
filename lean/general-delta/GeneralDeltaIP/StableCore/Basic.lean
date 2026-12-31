import GeneralDeltaChallenges.StableCore
import GeneralDeltaIP.EdgeMass.Results

/-! # Integral and fractional coordinates of a stable set relaxation

Every positively priced edge either joins a zero to a one or has
both endpoints in the core. Thus restricting prices to the core
preserves every fractional vertex charge.
-/

namespace GroupOptimization.GeneralDeltaIP.Stable.Relax

open Finset
open scoped Classical

variable {V : Type} [Fintype V] {G : Graph V} {A : Finset V} {w : V → ℤ}
  {x : V → ℚ} {μ : V → V → ℚ} {i j : V}

@[simp] theorem mem_ones : i ∈ ones x ↔ x i = 1 := by simp [ones]

@[simp] theorem mem_core : i ∈ core x ↔ 0 < x i ∧ x i < 1 := by simp [core]

theorem Feasible.core_sub (h : Feasible G A x) : core x ⊆ A := by
  intro i hi
  exact by_contra fun hn ↦ ((mem_core.mp hi).1.ne' (h.outside i hn))

theorem Feasible.ones_sub (h : Feasible G A x) : ones x ⊆ A := by
  intro i hi
  by_contra hn
  exact zero_ne_one ((h.outside i hn).symm.trans (mem_ones.mp hi))

theorem disjoint_ones_core (x : V → ℚ) : Disjoint (ones x) (core x) :=
  disjoint_left.mpr fun _ hi hj ↦ (mem_core.mp hj).2.ne (mem_ones.mp hi)

theorem Feasible.extend (h : Feasible G A x) (S : Finset V) (sub : S ⊆ core x)
    (ind : Independent G S) : Independent G (ones x ∪ S) := by
  intro i hi j hj e
  have inside := union_subset h.ones_sub (sub.trans h.core_sub)
  have bound := h.edge i (inside hi) j (inside hj) e
  rcases mem_union.mp hi with hi | hi <;> rcases mem_union.mp hj with hj | hj
  · linarith [mem_ones.mp hi, mem_ones.mp hj]
  · linarith [mem_ones.mp hi, (mem_core.mp (sub hj)).1]
  · linarith [(mem_core.mp (sub hi)).1, mem_ones.mp hj]
  exact ind hi hj e

theorem Feasible.out_core (h : Feasible G A x) (hi : i ∉ core x) : x i = 0 ∨ x i = 1 := by
  by_cases hz : x i = 0
  · exact .inl hz
  exact .inr ((h.upper i).eq_or_lt.resolve_right fun lt ↦
    hi (mem_core.mpr ⟨lt_of_le_of_ne (h.nonneg i) (Ne.symm hz),lt⟩))

theorem Prices.mate_core (p : Prices G A w x μ) (hi : i ∈ core x) (edge : μ i j ≠ 0 ∨ μ j i ≠ 0) :
    j ∈ core x := by
  obtain ⟨pos,small⟩ := mem_core.mp hi
  have tight : x i + x j = 1 := by
    rcases edge with e | e
    · exact p.tight i j (lt_of_le_of_ne (p.loads.nonneg i j) (Ne.symm e))
    rw [add_comm]
    exact p.tight j i (lt_of_le_of_ne (p.loads.nonneg j i) (Ne.symm e))
  exact mem_core.mpr ⟨by linarith,by linarith⟩

theorem Prices.core_supported (p : Prices G A w x μ) : Supported G (core x) (mask w (core x)) := by
  refine ⟨restrict μ (core x), ⟨?_,?_⟩, ?_⟩
  · intro i j
    exact ite_nonneg (p.loads.nonneg i j) le_rfl
  · intro i j hn
    unfold restrict at hn
    split at hn
    · rename_i he
      exact ⟨he.1,he.2,(p.loads.supported i j hn).2.2⟩
    contradiction
  intro i
  by_cases hi : i ∈ core x
  · rw [mask, ite_eq_left hi, ← p.fractional i (mem_core.mp hi).1 (mem_core.mp hi).2]
    refine sum_congr rfl fun j _ ↦ ?_
    by_cases hj : j ∈ core x
    · simp [restrict,hi,hj]
    have z : μ i j = 0 := by_contra fun e ↦ hj (p.mate_core hi (.inl e))
    have z' : μ j i = 0 := by_contra fun e ↦ hj (p.mate_core hi (.inr e))
    simp [restrict,hj,z,z']
  simp [mass, restrict, mask, hi]

end GroupOptimization.GeneralDeltaIP.Stable.Relax
