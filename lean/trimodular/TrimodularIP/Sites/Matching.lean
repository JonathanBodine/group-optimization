import TrimodularIP.Sites.Splitting

/-!
# Appendix A, four adjacent marks

After the restriction to four marked coordinates, the cone is still a
unit space. All statements keep the unmarked coordinates of each witness.
-/

set_option autoImplicit false
noncomputable section

namespace GroupOptimization.TrimodularIP.Sites.Clique

open Circuits Representatives Matrix Finset
open scoped Classical

variable {ι : Type} {V : Submodule ℝ (ι → ℝ)} {m : Fin 4 → ι} {x y : ι → ℤ}

/-- Total reading on the four distinguished positions. -/
def weight (m : Fin 4 → ι) (x : ι → ℤ) : ℤ := ∑ i, x (m i)

/-- All-mark vector with all four readings equal to one. -/
def FullPoint (V : Submodule ℝ (ι → ℝ)) (m : Fin 4 → ι) (x : ι → ℤ) : Prop :=
  ConePoint V x ∧ ∀ i, x (m i) = 1

/-- Triangle omitting mark t. -/
def Triangle (V : Submodule ℝ (ι → ℝ)) (m : Fin 4 → ι) (t : Fin 4) (x : ι → ℤ) : Prop :=
  ConePoint V x ∧ ∀ j, x (m j) = if j = t then 0 else 1

theorem weight_add (m : Fin 4 → ι) (x y : ι → ℤ) :
    weight m (x + y) = weight m x + weight m y := by simp [weight, sum_add_distrib]

theorem weight_sub (m : Fin 4 → ι) (x y : ι → ℤ) :
    weight m (x - y) = weight m x - weight m y := by simp [weight, sum_sub_distrib]

theorem weight_nonneg (m : Fin 4 → ι) (hx : 0 ≤ x) : 0 ≤ weight m x :=
  sum_nonneg fun i _ ↦ hx (m i)

theorem coord_le_weight (m : Fin 4 → ι) (hx : 0 ≤ x) (i : Fin 4) : x (m i) ≤ weight m x :=
  single_le_sum (f := fun j ↦ x (m j)) (fun j _ ↦ hx (m j)) (mem_univ i)

theorem zero_marks (hx : 0 ≤ x) (hw : weight m x = 0) (i : Fin 4) : x (m i) = 0 :=
  le_antisymm ((coord_le_weight m hx i).trans hw.le) (hx (m i))

theorem FullPoint.total (hx : FullPoint V m x) : weight m x = 4 := by
  simp [weight, hx.2]

variable [Fintype ι]

/-- Ray exclusions inherited by the coordinate face. -/
def Excludes (V : Submodule ℝ (ι → ℝ)) (m : Fin 4 → ι) : Prop :=
  ∀ q, Circuit V q → 0 ≤ q → weight m q ≠ 1 ∧ weight m q ≠ 4

/-- An integral vector of positive weight contains a marked positive ray. -/
theorem peel_mark (hv : UnitSpace V) (hx : ConePoint V x) (hw : 0 < weight m x) :
    ∃ q, Circuit V q ∧ 0 ≤ q ∧ 0 < weight m q ∧ ConePoint V (x - q) := by
  obtain ⟨i, hi⟩ : ∃ i, x (m i) ≠ 0 := by
    by_contra! hz
    simp [weight, hz] at hw
  obtain ⟨q, hq, hp, he, hr⟩ := hx.peel_at hv hi
  have hu := coord_le_weight m hp i
  exact ⟨q, hq, hp, by omega, hr⟩

theorem no_singleton (hv : UnitSpace V) (he : Excludes V m) (hx : ConePoint V x) :
    weight m x ≠ 1 := by
  intro hw
  obtain ⟨q, hq, hp, hl, hr⟩ := peel_mark hv hx (by rw [hw]; decide : 0 < weight m x)
  have hy := weight_nonneg m hr.2
  rw [weight_sub] at hy
  exact (he q hq hp).1 (by omega)

/-- A full vector is the sum of two pair rays plus an unmarked point.
The two pairs are complementary, since each mark has total reading one. -/
theorem perfect_matching (hv : UnitSpace V) (he : Excludes V m) (hx : FullPoint V m x) :
    ∃ q r z, Circuit V q ∧ 0 ≤ q ∧ weight m q = 2 ∧
      Circuit V r ∧ 0 ≤ r ∧ weight m r = 2 ∧ ConePoint V z ∧ weight m z = 0 ∧
      x = q + r + z ∧ ∀ i, q (m i) + r (m i) = 1 := by
  have hw := hx.total
  obtain ⟨q, hq, hp, hl, hy⟩ := peel_mark hv hx.1 (by rw [hw]; decide : 0 < weight m x)
  have hb := weight_nonneg m hy.2
  have hs := no_singleton hv he hy
  rw [weight_sub] at hb hs
  obtain ⟨h1, h4⟩ := he q hq hp
  have h2 : weight m q = 2 := by omega
  have hyw : weight m (x - q) = 2 := by rw [weight_sub, hw, h2]; decide
  obtain ⟨r, hr, hrp, hrl, hz⟩ := peel_mark hv hy (by rw [hyw]; decide : 0 < weight m (x - q))
  have hzb := weight_nonneg m hz.2
  rw [weight_sub] at hzb
  have hr1 := (he r hr hrp).1
  have hr2 : weight m r = 2 := by omega
  have hzw : weight m (x - q - r) = 0 := by rw [weight_sub, hyw, hr2]; decide
  refine ⟨q, r, _, hq, hp, h2, hr, hrp, hr2, hz, hzw, by abel, fun i ↦ ?_⟩
  have h := zero_marks hz.2 hzw i
  simp only [Pi.sub_apply, hx.2] at h
  omega

end GroupOptimization.TrimodularIP.Sites.Clique
