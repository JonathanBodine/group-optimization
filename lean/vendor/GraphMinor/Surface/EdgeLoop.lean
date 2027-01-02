-- Trimmed from upstream commit 6b9cb9dd for this release.
module

public import GraphMinor.Surface.Cap
public import GraphMinor.Surface.ChartCells

/-!
# An `O`-arc in a graph as a loop of edges

Let `P` be an `O`-arc in a graph. Going once around `P` we pass through finitely many edges, each of them as a whole
(`exists_edge_loop`). The loop is parametrized by `[0, m]`, and on each `[p, p + 1]` it runs along the given
parametrization of an edge, forwards or backwards.
-/

@[expose] public section

namespace GraphMinor.Surface

open Set Topology Metric

universe u

local notation "𝕀" => unitInterval

variable {X : Type u} [TopologicalSpace X] [T2Space X] {V : Set X} {E : Set (Set X)}

/-- A connected set in an arc that contains both ends is the whole arc. -/
theorem IsLineWithEnds.eq_of_subset {L J : Set X} {u v : X} (hl : IsLineWithEnds L u v) (hJ : IsPreconnected J)
    (hs : J ⊆ L) (hu : u ∈ J) (hv : v ∈ J) : J = L := by
  obtain ⟨a, ha, rfl, rfl, rfl⟩ := hl.exists_arc
  refine subset_antisymm hs ?_
  have hemb : IsEmbedding a := (ha.1.isClosedEmbedding ha.2).isEmbedding
  have hpc : IsPreconnected (a ⁻¹' J) := by
    refine hemb.isInducing.isPreconnected_image.mp ?_
    rw [image_preimage_eq_inter_range, inter_eq_left.mpr hs]
    exact hJ
  rintro _ ⟨t, rfl⟩
  exact hpc.ordConnected.out hu hv ⟨unitInterval.nonneg t, unitInterval.le_one t⟩

/-- The circle `P` as a loop on the unit interval from a given point of `P`. -/
theorem IsOArc.exists_iota {P : Set X} (hP : IsOArc P) {v : X} (hv : v ∈ P) :
    ∃ ι : ℝ → X, Continuous ι ∧ ι 0 = v ∧ ι 1 = v ∧ InjOn ι (Ico 0 1) ∧ InjOn ι (Ioc 0 1) ∧ ι '' Ico 0 1 = P := by
  obtain ⟨φ⟩ := id hP
  obtain ⟨θ0, hθ0⟩ : ∃ θ : ℝ, Circle.exp θ = φ.symm ⟨v, hv⟩ := ⟨Complex.arg _, Circle.exp_arg _⟩
  let ι : ℝ → X := fun t => (φ (Circle.exp (θ0 + 2 * Real.pi * t))).1
  have hpi := Real.pi_pos
  have hinj : ∀ x y : ℝ, |x - y| < 1 → ι x = ι y → x = y := fun x y hxy he => by
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.mp (φ.injective (Subtype.ext he))
    have h1 : x - y = m := by
      have h2 : (2 * Real.pi) * (x - y) = (2 * Real.pi) * m := by linarith
      exact mul_left_cancel₀ (by positivity) h2
    rw [h1] at hxy
    have h3 : |m| < 1 := by exact_mod_cast hxy
    have h4 : m = 0 := Int.abs_lt_one_iff.mp h3
    rw [h4] at h1
    simp only [Int.cast_zero] at h1
    linarith
  have h0 : ι 0 = v := by
    simp only [ι, mul_zero, add_zero, hθ0]
    simp
  have h1 : ι 1 = v := by
    have : Circle.exp (θ0 + 2 * Real.pi * 1) = Circle.exp θ0 := by
      rw [mul_one, Circle.exp_add, Circle.exp_two_pi, mul_one]
    simp only [ι, this, hθ0]
    simp
  refine ⟨ι, ?_, h0, h1, ?_, ?_, ?_⟩
  · exact continuous_subtype_val.comp (φ.continuous.comp (Circle.exp.continuous.comp (by fun_prop)))
  · intro x hx y hy he
    exact hinj x y (abs_lt.mpr ⟨by linarith [hx.1, hy.2], by linarith [hx.2, hy.1]⟩) he
  · intro x hx y hy he
    exact hinj x y (abs_lt.mpr ⟨by linarith [hx.1, hy.2], by linarith [hx.2, hy.1]⟩) he
  · ext z
    constructor
    · rintro ⟨t, -, rfl⟩
      exact (φ _).2
    · intro hz
      obtain ⟨t, ht, e⟩ := exists_circle_angle (Circle.exp θ0) (φ.symm ⟨z, hz⟩)
      rw [← Circle.exp_add] at e
      refine ⟨t / (2 * Real.pi), ⟨by have := ht.1; positivity, ?_⟩, ?_⟩
      · rw [div_lt_one (by positivity)]
        exact ht.2
      · simp only [ι]
        rw [show 2 * Real.pi * (t / (2 * Real.pi)) = t by field_simp, ← e]
        simp


end GraphMinor.Surface
