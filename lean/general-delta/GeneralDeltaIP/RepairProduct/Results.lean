import GeneralDeltaChallenges.RepairPotential
import GeneralDeltaIP.PairGeneration.Results
import GeneralDeltaIP.GroupFresh.Basic
import GeneralDeltaIP.Binary.Duality

/-! # Pair generation and closure of the dual under pointwise products -/

namespace GroupOptimization.GeneralDeltaIP.PairRepair

open Relations Binary Function Finset
open scoped Classical

variable {I : Type} [Fintype I] {W : Space I}

/-- A single equation of weight at most two imposes a zero or an equality. -/
private theorem lightProduct {x y z : Bits I} (small : wt z ≤ 2)
    (left : z ⬝ᵥ x = 0) (right : z ⬝ᵥ y = 0) : z ⬝ᵥ (x*y) = 0 := by
  by_cases eq : (support z).ncard = 2
  · obtain ⟨a, b, ne, supp⟩ := Set.ncard_eq_two.mp eq
    have same : z = pair a b := bits_equal (supp.trans (support_pair ne).symm)
    simp only [same, pair, add_dotProduct, single_dotProduct, one_mul, Pi.mul_apply] at left right ⊢
    exact (by decide : ∀ a b c d : ZMod 2, a+b = 0 → c+d = 0 → a*c + b*d = 0)
      _ _ _ _ left right
  have single : (support z).Subsingleton :=
    Set.ncard_le_one_iff_subsingleton.mp (by unfold wt at small; omega)
  unfold dotProduct at left ⊢
  apply sum_eq_zero
  intro a _
  by_cases ha : z a = 0
  · rw [ha, zero_mul]
  rw [sum_eq_single_of_mem a (mem_univ _)] at left
  · rw [Pi.mul_apply, ← mul_assoc, left, zero_mul]
  intro b _ ne
  exact mul_eq_zero_of_left (by_contra fun hb ↦ ne (single hb ha)) _

/-- A smallest dual support through a given coordinate consists of
coordinates that agree with it under every dual reading. -/
private theorem sameOnSupport (closed : multiplicative (dual W)) {a : I}
    (live : ∃ y ∈ dual W, y a ≠ 0) :
    ∃ y ∈ dual W, y a ≠ 0 ∧ ∀ b ∈ support y, ∀ z ∈ dual W, z a = z b := by
  let A := {y ∈ dual W | y a ≠ 0}
  obtain ⟨y, ⟨hy, hit⟩, least⟩ := Set.exists_min_image A wt A.toFinite live
  refine ⟨y, hy, hit, ?_⟩
  intro b hb z hz
  by_contra ne
  let t := y + y*z - z a • y
  have mem : t ∈ dual W := (dual W).sub_mem ((dual W).add_mem hy (closed y hy z hz))
    ((dual W).smul_mem _ hy)
  have keep : t a ≠ 0 := by
    simpa [t, mul_comm] using hit
  have clear : t b = 0 := by
    change y b + y b * z b - z a * y b = 0
    exact (by decide : ∀ u v w : ZMod 2, v ≠ w → u + u*w - v*u = 0) _ _ _ ne
  have smaller : support t ⊂ support y := by
    refine ⟨?_, fun sub ↦ sub hb clear⟩
    intro i hi off
    apply hi
    simp [t, off]
  exact (Set.ncard_lt_ncard smaller).not_ge (least t ⟨mem, keep⟩)

/-- An elementary word meeting a live dual coordinate must meet a second
one in its minimal dual support, and those two already form a word. -/
private theorem elementaryLight (closed : multiplicative (dual W))
    {x : Bits I} (elem : Pair.Elementary W x) : wt x ≤ 2 := by
  obtain ⟨a, ha⟩ := Function.ne_iff.mp elem.2.1
  change x a ≠ 0 at ha
  by_cases live : ∃ y ∈ dual W, y a ≠ 0
  · obtain ⟨y, hy, hit, same⟩ := sameOnSupport closed live
    have second : ∃ b, b ≠ a ∧ x b ≠ 0 ∧ y b ≠ 0 := by
      by_contra none
      have zero := mem_dual.mp hy x elem.1
      rw [dotProduct, sum_eq_single_of_mem a (mem_univ _)] at zero
      · exact mul_ne_zero ha hit zero
      intro b _ ne
      by_contra nz
      exact none ⟨b, ne, left_ne_zero_of_mul nz, right_ne_zero_of_mul nz⟩
    obtain ⟨b, ne, hb, hb'⟩ := second
    have mem : pair a b ∈ W := by
      rw [← dual_dual W]
      apply mem_dual.mpr
      intro z hz
      rw [pair, dotProduct_add, dotProduct_single, dotProduct_single, mul_one, mul_one,
        same b hb' z hz]
      exact (by decide : ∀ a : ZMod 2, a + a = 0) _
    have nz : pair a b ≠ 0 := by
      intro zero
      have h : a ∈ support (pair a b) := by rw [support_pair ne.symm]; simp
      exact h (congrFun zero a)
    have sub : support (pair a b) ⊆ support x := by
      rw [support_pair ne.symm]
      exact Set.insert_subset ha (Set.singleton_subset_iff.mpr hb)
    apply (Set.ncard_le_ncard (elem.2.2 _ mem nz sub)).trans
    rw [support_pair ne.symm, Set.ncard_pair ne.symm]
  push Not at live
  have mem : Pi.single a 1 ∈ W := by
    rw [← dual_dual W]
    apply mem_dual.mpr
    intro z hz
    rw [dotProduct_single, live z hz, zero_mul]
  have nz : (Pi.single a 1 : Bits I) ≠ 0 := by
    intro eq
    simpa using congrFun eq a
  have sub : support (Pi.single a 1 : Bits I) ⊆ {a} := by
    intro i hi
    by_contra miss
    exact hi (Pi.single_eq_of_ne (show i ≠ a from miss) _)
  have small := elem.2.2 _ mem nz (sub.trans (Set.singleton_subset_iff.mpr ha))
  exact (Set.ncard_le_ncard (small.trans sub)).trans (by simp)

theorem generatedDual : GeneratedDual := by
  intro I _ W
  constructor
  · intro gen x hx y hy
    have all : W ≤ LinearMap.ker (dotProductBilin (ZMod 2) (ZMod 2) (x*y)) := by
      apply gen.trans
      apply Submodule.span_le.mpr
      rintro z ⟨mem, small⟩
      apply LinearMap.mem_ker.mpr
      exact (dotProduct_comm (x*y) z).trans
        (lightProduct small (mem_dual.mp hx z mem) (mem_dual.mp hy z mem))
    exact mem_dual.mpr fun z hz ↦ (dotProduct_comm z (x*y)).trans (all hz)
  intro closed
  exact (span_elementary W).trans (Submodule.span_mono fun _ h ↦ ⟨h.1, elementaryLight closed h⟩)

end GroupOptimization.GeneralDeltaIP.PairRepair
