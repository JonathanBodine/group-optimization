import TrimodularIP.Sites.Matching

/-!
# Appendix A, triangle vectors

Two-way splitting of a triangle of pair rays produces two triangle
vectors. Three-way splitting makes every additive invariant of full
vectors constant on triangles with a fixed omitted mark.
-/

set_option autoImplicit false
noncomputable section

namespace GroupOptimization.TrimodularIP.Sites.Clique

open Circuits Representatives Matrix Finset
open scoped Classical

variable {ι : Type} [Fintype ι] {V : Submodule ℝ (ι → ℝ)} {m : Fin 4 → ι}
  {a b c t : Fin 4} {p q r x y : ι → ℤ}

/-- A pair ray with the two named marks. -/
def PairRay (V : Submodule ℝ (ι → ℝ)) (m : Fin 4 → ι) (a b : Fin 4) (q : ι → ℤ) : Prop :=
  Circuit V q ∧ 0 ≤ q ∧ ∀ j, q (m j) = if j = a ∨ j = b then 1 else 0

def AllPairs (V : Submodule ℝ (ι → ℝ)) (m : Fin 4 → ι) : Prop :=
  ∀ a b : Fin 4, a ≠ b → ∃ q, PairRay V m a b q

theorem PairRay.point (h : PairRay V m a b q) : ConePoint V q :=
  ⟨h.1.elementary.mem, h.2.1⟩

theorem PairRay.total (h : PairRay V m a b q) (hab : a ≠ b) : weight m q = 2 := by
  have he (j : Fin 4) : q (m j) = (if j = a then 1 else 0) + (if j = b then 1 else 0) := by
    rw [h.2.2]
    by_cases ha : j = a
    · subst j
      simp [hab]
    · simp [ha]
  simp [weight, he, sum_add_distrib]

/-- An ordering of the other three marks. -/
def Others (t a b c : Fin 4) : Prop :=
  a ≠ b ∧ b ≠ c ∧ c ≠ a ∧ ∀ i, (i = a ∨ i = b ∨ i = c) ↔ i ≠ t

theorem others (t : Fin 4) : ∃ a b c, Others t a b c := by
  refine ⟨t + 1, t + 2, t + 3, ?_⟩
  exact (by unfold Others; decide : ∀ j : Fin 4, Others j (j+1) (j+2) (j+3)) t

theorem triangle_split (hv : UnitSpace V) (ho : Others t a b c)
    (hp : PairRay V m a b p) (hq : PairRay V m b c q) (hr : PairRay V m c a r) :
    ∃ x y, Triangle V m t x ∧ Triangle V m t y ∧ p + q + r = x + y := by
  obtain ⟨x, y, hx, hy, hsum, hb⟩ := ((hp.point.add hq.point).add hr.point).split_two hv
  have he (j : Fin 4) : (p + q + r) (m j) = 2 * (if j = t then 0 else 1) := by
    simp only [Pi.add_apply, hp.2.2, hq.2.2, hr.2.2]
    obtain ⟨hab, hbc, hca, hc⟩ := ho
    by_cases h : j = t
    · have hn := mt (hc j).mp (not_not.mpr h)
      simp only [not_or] at hn
      rw [ite_eq_right (not_or.mpr ⟨hn.1, hn.2.1⟩), ite_eq_right (not_or.mpr hn.2),
        ite_eq_right (not_or.mpr ⟨hn.2.2, hn.1⟩), ite_eq_left h]
      decide
    · rw [ite_eq_right h]
      rcases (hc j).mpr h with h' | h' | h' <;> subst j <;>
        simp [hab, hab.symm, hbc, hbc.symm, hca, hca.symm]
  exact ⟨x, y, ⟨hx, fun j ↦ (hb _ _ (he j)).1⟩, ⟨hy, fun j ↦ (hb _ _ (he j)).2⟩, hsum⟩

theorem triangle_exists (hv : UnitSpace V) (ha : AllPairs V m) (t : Fin 4) :
    ∃ x, Triangle V m t x := by
  obtain ⟨a, b, c, h⟩ := others t
  obtain ⟨p, hp⟩ := ha a b h.1
  obtain ⟨q, hq⟩ := ha b c h.2.1
  obtain ⟨r, hr⟩ := ha c a h.2.2.1
  obtain ⟨x, _, hx, _⟩ := triangle_split hv h hp hq hr
  exact ⟨x, hx⟩

/-- Any four triangles with different omitted marks split into three
full points. -/
theorem four_triangles (hv : UnitSpace V) (ho : Others t a b c)
    (hx : Triangle V m t x) (hp : Triangle V m a p)
    (hq : Triangle V m b q) (hr : Triangle V m c r) :
    ∃ u v w, FullPoint V m u ∧ FullPoint V m v ∧ FullPoint V m w ∧
      x + p + q + r = u + v + w := by
  obtain ⟨u, v, w, hu, hv', hw, he, hb⟩ :=
    (((hx.1.add hp.1).add hq.1).add hr.1).split_three hv
  have eq (j : Fin 4) : (x + p + q + r) (m j) = 3 * 1 := by
    simp only [Pi.add_apply, hx.2, hp.2, hq.2, hr.2]
    obtain ⟨hab, hbc, hca, hc⟩ := ho
    by_cases h : j = t
    · have hn := mt (hc j).mp (not_not.mpr h)
      simp only [not_or] at hn
      rw [ite_eq_left h, ite_eq_right hn.1, ite_eq_right hn.2.1, ite_eq_right hn.2.2]
      decide
    · rw [ite_eq_right h]
      rcases (hc j).mpr h with h' | h' | h' <;> subst j <;>
        simp [hab, hab.symm, hbc, hbc.symm, hca, hca.symm]
  exact ⟨u, v, w, ⟨hu, fun j ↦ (hb _ _ (eq j)).1⟩, ⟨hv', fun j ↦ (hb _ _ (eq j)).2.1⟩,
    ⟨hw, fun j ↦ (hb _ _ (eq j)).2.2⟩, he⟩

/-- Every additive form vanishing on full points has a constant value
on triangles omitting any fixed mark. -/
theorem triangle_constant (hv : UnitSpace V) (ha : AllPairs V m)
    (f : (ι → ℤ) →+ ℤ) (hf : ∀ z, FullPoint V m z → f z = 0)
    (hx : Triangle V m t x) (hy : Triangle V m t y) : f x = f y := by
  obtain ⟨a, b, c, ho⟩ := others t
  obtain ⟨p, hp⟩ := triangle_exists hv ha a
  obtain ⟨q, hq⟩ := triangle_exists hv ha b
  obtain ⟨r, hr⟩ := triangle_exists hv ha c
  have hz (z : ι → ℤ) (h : Triangle V m t z) : f z + f p + f q + f r = 0 := by
    obtain ⟨u, v, w, hu, hv', hw, he⟩ := four_triangles hv ho h hp hq hr
    rw [← map_add, ← map_add, ← map_add, he, map_add, map_add, hf _ hu, hf _ hv', hf _ hw]
    simp
  exact add_right_cancel (add_right_cancel (add_right_cancel ((hz x hx).trans (hz y hy).symm)))

/-- Evaluating an invariant on a triangle needs only the three pair rays. -/
theorem triangle_identity (hv : UnitSpace V) (ha : AllPairs V m)
    (f : (ι → ℤ) →+ ℤ) (hf : ∀ z, FullPoint V m z → f z = 0)
    (ho : Others t a b c) (hp : PairRay V m a b p) (hq : PairRay V m b c q)
    (hr : PairRay V m c a r) (hx : Triangle V m t x) :
    2 * f x = f p + f q + f r := by
  obtain ⟨y, z, hy, hz, he⟩ := triangle_split hv ho hp hq hr
  rw [← map_add, ← map_add, he, map_add, ← triangle_constant hv ha f hf hx hy,
    ← triangle_constant hv ha f hf hx hz, two_mul]

end GroupOptimization.TrimodularIP.Sites.Clique
