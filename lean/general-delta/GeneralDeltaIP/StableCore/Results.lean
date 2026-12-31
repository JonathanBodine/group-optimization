import GeneralDeltaIP.StableCore.Value

/-! # Persistency on the integral coordinates

Against an independent set outside the core, the ones collect at
least as much mass on each priced edge. Lower and upper bound prices
can only improve the comparison in favor of the ones.
-/

namespace GroupOptimization.GeneralDeltaIP.Stable.Relax

open Finset
open scoped Classical

variable {V : Type} [Fintype V] {G : Graph V} {A : Finset V} {w : V → ℤ}
  {x : V → ℚ} {μ : V → V → ℚ} {Z : Finset V}

private theorem compare_vertex (p : Prices G A w x μ) (h : Feasible G A x)
    (sub : Z ⊆ A) (off : ∀ i ∈ Z, i ∉ core x) (i : V) :
    (w i : ℚ) * (bit Z i - bit (ones x) i) ≤ mass μ i * (bit Z i - bit (ones x) i) := by
  by_cases one : x i = 1
  · apply mul_le_mul_of_nonpos_right (p.one i one)
    by_cases hi : i ∈ Z <;> simp [bit, one, hi]
  by_cases hi : i ∈ Z
  · have hz := (h.out_core (off i hi)).resolve_right one
    simpa [bit,hi,one] using p.zero i (sub hi) hz
  simp [bit,hi,one]

private theorem compare_edge (p : Prices G A w x μ) (h : Feasible G A x)
    (off : ∀ i ∈ Z, i ∉ core x) (ind : Independent G Z)
    (i j : V) (e : μ i j ≠ 0) :
    bit Z i - bit (ones x) i + (bit Z j - bit (ones x) j) ≤ 0 := by
  by_cases hi : i ∈ core x
  · have hj := p.mate_core hi (.inl e)
    have zi : i ∉ Z := fun hz ↦ off i hz hi
    have zj : j ∉ Z := fun hz ↦ off j hz hj
    simp [bit,zi,zj,(mem_core.mp hi).2.ne,(mem_core.mp hj).2.ne]
  have upper : bit Z i + bit Z j ≤ 1 := by
    by_cases zi : i ∈ Z
    · have zj : j ∉ Z := fun hz ↦ ind zi hz (p.loads.supported i j e).2.2
      simp [bit,zi,zj]
    by_cases zj : j ∈ Z <;> simp [bit,zi,zj]
  have tight := p.tight i j (lt_of_le_of_ne (p.loads.nonneg i j) (Ne.symm e))
  have paid : bit (ones x) i + bit (ones x) j = 1 := by
    rcases h.out_core hi with hz | hz
    · simp [bit,hz,show x j = 1 by linarith]
    simp [bit,hz,show x j = 0 by linarith]
  linarith

theorem Prices.core_bound (p : Prices G A w x μ) (h : Feasible G A x)
    (Y : Finset V) (sub : Y ⊆ A) (ind : Independent G Y) :
    (∑ i ∈ Y, w i) ≤ (∑ i ∈ ones x, w i) + ∑ i ∈ Y ∩ core x, w i := by
  let Z := Y \ core x
  have inside : Z ⊆ Y := sdiff_subset
  have off : ∀ i ∈ Z, i ∉ core x := fun _ hi ↦ (mem_sdiff.mp hi).2
  have free : Independent G Z := fun _ hi _ hj ↦ ind (inside hi) (inside hj)
  have le : profit w (bit Z) - profit w (bit (ones x)) ≤ 0 := by
    unfold profit
    rw [← sum_sub_distrib]
    simp_rw [← mul_sub]
    refine (sum_le_sum fun i _ ↦ compare_vertex p h (inside.trans sub) off i).trans ?_
    rw [chargeSum]
    refine sum_nonpos fun i _ ↦ sum_nonpos fun j _ ↦ ?_
    by_cases e : μ i j = 0
    · rw [e,zero_mul]
    exact mul_nonpos_of_nonneg_of_nonpos (p.loads.nonneg i j) (compare_edge p h off free i j e)
  rw [bit_profit,bit_profit,sub_nonpos] at le
  have z : ∑ i ∈ Z, w i ≤ ∑ i ∈ ones x, w i := by exact_mod_cast le
  have sep : Disjoint Z (Y ∩ core x) :=
    disjoint_left.mpr fun i hi hj ↦ off i hi (mem_inter.mp hj).2
  have cover : Z ∪ (Y ∩ core x) = Y := by simp [Z]
  calc
    _ = (∑ i ∈ Z, w i) + ∑ i ∈ Y ∩ core x, w i := by rw [← sum_union sep, cover]
    _ ≤ _ := add_le_add_left z _

theorem persistent : Persistent := by
  intro V _ G A w x μ opt p
  have h := opt.toFeasible
  exact ⟨h.core_sub,h.ones_sub,disjoint_ones_core x,p.core_supported,h.extend,
    p.core_bound h,p.core_value h⟩

end GroupOptimization.GeneralDeltaIP.Stable.Relax
