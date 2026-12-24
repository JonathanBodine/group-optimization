import TrimodularIP.Sites.CliqueRestriction

/-!
# A triangle and its three incident pairs force a clique (lem:neighbors)

We work on the four-mark face with the common neighbor numbered 0.
The key decomposition splits the sum of two copies of the triangle
and the three incident pairs into three full points. Each full point
has a matching by the argument of Appendix A. Removing its center
pair leaves two marks. Splitting the sum of the three remainders
into halves forces each leaf to occur at most twice, so every leaf
pair occurs. This replaces the projection and site minimizations
in the proof of Lemma 8.5.
-/

set_option autoImplicit false
noncomputable section

namespace GroupOptimization.TrimodularIP.Neighbors

open Circuits Sites Sites.Clique Finset
open scoped Classical

variable {ι : Type} [Fintype ι] {V : Submodule ℝ (ι → ℝ)} {m : Fin 4 → ι}
  {x y : ι → ℤ}

/-- Nonnegativity of H = s - 2 X₀ on all nonnegative lattice points. -/
theorem center_bound {x : ι → ℤ} (hv : UnitSpace V) (he : Excludes V m) (hx : ConePoint V x) :
    2 * x (m 0) ≤ weight m x := by
  by_cases h : x (m 0) = 0
  · rw [h, mul_zero]
    exact weight_nonneg _ hx.2
  obtain ⟨q, hq, hp, hc, hr⟩ := hx.peel_at hv h
  have hq' : 2 ≤ weight m q := by
    have := coord_le_weight m hp 0
    have := (he q hq hp).1
    omega
  have hi := center_bound hv he hr
  rw [Pi.sub_apply, weight_sub] at hi
  omega
termination_by (x (m 0)).toNat
decreasing_by
  rw [Pi.sub_apply]
  have : 0 ≤ x (m 0) := hx.2 _
  omega

/-- Weight three comes from one primitive ray and unmarked terms. -/
theorem binary_three (hv : UnitSpace V) (he : Excludes V m)
    (hx : ConePoint V x) (hx3 : weight m x = 3) (i : Fin 4) :
    x (m i) ≤ 1 := by
  obtain ⟨q, hq, hp, hw, hr⟩ := peel_mark hv hx (by omega : 0 < weight m x)
  have hq1 := (he q hq hp).1
  have hr1 := no_singleton hv he hr
  have hn := weight_nonneg m hr.2
  have hr0 : weight m (x - q) = 0 := by
    rw [weight_sub] at hr1 hn ⊢
    omega
  have h := zero_marks hr.2 hr0 i
  rw [Pi.sub_apply] at h
  have hle := (abs_le.mp (hv.unit q hq (m i))).2
  omega

/-- Each full point splits into a term of weight two through the
center and a complementary point of weight two avoiding it. -/
theorem remove_center_pair (hv : UnitSpace V) (he : Excludes V m)
    (hx : FullPoint V m x) :
    ∃ a b, ConePoint V a ∧ ConePoint V b ∧ x = a + b ∧
      weight m a = 2 ∧ a (m 0) = 1 ∧ weight m b = 2 ∧ b (m 0) = 0 := by
  obtain ⟨q, hq, hp, hc, hr⟩ := hx.1.peel_at hv (show x (m 0) ≠ 0 by rw [hx.2]; decide)
  have hl := coord_le_weight m hp 0
  obtain ⟨h1, h4⟩ := he q hq hp
  have hn := weight_nonneg m hr.2
  have hs := no_singleton hv he hr
  rw [weight_sub, hx.total] at hn hs
  refine ⟨q, _, ⟨hq.elementary.mem, hp⟩, hr, by abel, by omega, hc, ?_, ?_⟩
  · rw [weight_sub, hx.total]
    omega
  · rw [Pi.sub_apply, hc, hx.2, sub_self]

/-- The central pair sum has the same weight as two times its
central coordinate. The split into three full points keeps all
unmarked coordinates in the resulting vector identity. -/
theorem full_splitting (hv : UnitSpace V) {v p q r : ι → ℤ}
    (ht : Triangle V m 0 v)
    (hp : PairRay V m 0 1 p) (hq : PairRay V m 0 2 q) (hr : PairRay V m 0 3 r) :
    ∃ x y z, FullPoint V m x ∧ FullPoint V m y ∧ FullPoint V m z ∧
      v + v + (p + q + r) = x + y + z := by
  obtain ⟨x, y, z, hx, hy, hz, hs, hb⟩ :=
    ((ht.1.add ht.1).add ((hp.point.add hq.point).add hr.point)).split_three hv
  have hall (j : Fin 4) : (v + v + (p + q + r)) (m j) = 3 * 1 := by
    simp only [Pi.add_apply, ht.2, hp.2.2, hq.2.2, hr.2.2]
    fin_cases j <;> decide
  exact ⟨x, y, z, ⟨hx, fun j ↦ (hb _ _ (hall j)).1⟩,
    ⟨hy, fun j ↦ (hb _ _ (hall j)).2.1⟩, ⟨hz, fun j ↦ (hb _ _ (hall j)).2.2⟩, hs⟩

/-- Each half has weight at least three. Where A and S both vanish
we have P = 2v, so the split agrees with v. Elsewhere A + S dominates
the binary vector v. Apply H ≥ 0 to y + A + S - v. -/
theorem half_lower (hv : UnitSpace V) (he : Excludes V m)
    {v A S P : ι → ℤ} (ht : Triangle V m 0 v) (hb : ∀ i, v i ≤ 1)
    (ha : ConePoint V A) (hs : ConePoint V S) (h : v + v + A = S + P)
    (hA : weight m A = 2 * A (m 0)) (hS : weight m S = 2 * S (m 0))
    (hy : ConePoint V y) (hy' : ∀ i a, P i = 2 * a → y i = a) :
    3 ≤ weight m y := by
  have hle : v ≤ y + A + S := by
    intro i
    have hai : 0 ≤ A i := ha.2 i
    have hsi : 0 ≤ S i := hs.2 i
    have hyi : 0 ≤ y i := hy.2 i
    simp only [Pi.add_apply]
    by_cases hz : A i + S i = 0
    · have hi := congrFun h i
      simp only [Pi.add_apply] at hi
      have := hy' i (v i) (by omega)
      omega
    · have := hb i
      omega
  have hv3 : weight m v = 3 := by
    simp [weight, ht.2, Fin.sum_univ_succ]
  have hf := center_bound hv he (((hy.add ha).add hs).sub ht.1 hle)
  simp only [Pi.sub_apply, Pi.add_apply, weight_sub, weight_add, hv3, ht.2, ite_true] at hf
  have h0 : 0 ≤ y (m 0) := hy.2 _
  omega

/-- Each leaf occurs at most twice in P, the sum of the three
complementary pairs. -/
theorem leaf_bound (hv : UnitSpace V) (he : Excludes V m)
    {v A S P : ι → ℤ} (ht : Triangle V m 0 v) (hb : ∀ i, v i ≤ 1)
    (ha : ConePoint V A) (hs : ConePoint V S) (hp : ConePoint V P)
    (h : v + v + A = S + P)
    (hA : weight m A = 2 * A (m 0)) (hS : weight m S = 2 * S (m 0))
    (hP : weight m P = 6) (i : Fin 4) :
    P (m i) ≤ 2 := by
  obtain ⟨y, z, hy, hz, hsum, hsplit⟩ := hp.split_two hv
  have hy3 := half_lower hv he ht hb ha hs h hA hS hy (fun i a h ↦ (hsplit i a h).1)
  have hz3 := half_lower hv he ht hb ha hs h hA hS hz (fun i a h ↦ (hsplit i a h).2)
  rw [hsum, weight_add] at hP
  have hyi := binary_three hv he hy (by omega : weight m y = 3) i
  have hzi := binary_three hv he hz (by omega : weight m z = 3) i
  rw [hsum, Pi.add_apply]
  omega

/-- A two-mark point vanishing on the center and the remaining leaf
must realize the designated pair. -/
theorem pair_of_weight_two (hv : UnitSpace V) (he : Excludes V m)
    {a b d : Fin 4} (hab : a ≠ b) (hd : ∀ j, j ≠ a → j ≠ b → j = 0 ∨ j = d)
    (hx : ConePoint V x) (hw : weight m x = 2) (hc : x (m 0) = 0) (hz : x (m d) = 0) :
    ∃ q, PairRay V m a b q := by
  obtain ⟨q, hq, hp, hl, hr⟩ := peel_mark hv hx (by omega : 0 < weight m x)
  have hq1 := (he q hq hp).1
  have hn := weight_nonneg m hr.2
  rw [weight_sub] at hn
  have hq2 : weight m q = 2 := by omega
  have hzero (j : Fin 4) (hja : j ≠ a) (hjb : j ≠ b) : q (m j) = 0 := by
    have hxj : x (m j) = 0 := (hd j hja hjb).elim (fun e ↦ e.symm ▸ hc) (fun e ↦ e.symm ▸ hz)
    have h1 : 0 ≤ q (m j) := hp _
    have h2 : 0 ≤ (x - q) (m j) := hr.2 _
    rw [Pi.sub_apply, hxj] at h2
    omega
  have hsum : q (m a) + q (m b) = 2 := by
    have hu := sum_subset (subset_univ ({a,b} : Finset (Fin 4))) (f := fun j ↦ q (m j))
      (by intro j _ hj; simp at hj; exact hzero j hj.1 hj.2)
    rw [sum_pair hab] at hu
    exact hu.trans hq2
  have ha := (abs_le.mp (hv.unit q hq (m a))).2
  have hb := (abs_le.mp (hv.unit q hq (m b))).2
  refine ⟨q, hq, hp, fun j ↦ ?_⟩
  split
  · next h => rcases h with rfl | rfl <;> omega
  · next h => exact hzero j (not_or.mp h).1 (not_or.mp h).2

/-- All three leaf pairs follow from the three incident pairs and
the opposite triangle. The statement allows repeated coordinates. -/
theorem all_pairs (hv : UnitSpace V) (he : Excludes V m)
    {v : ι → ℤ} (ht : Triangle V m 0 v) (hb : ∀ i, v i ≤ 1)
    (ha : ∀ j, j ≠ 0 → ∃ q, PairRay V m 0 j q) :
    AllPairs V m := by
  obtain ⟨p, hp⟩ := ha 1 (by decide)
  obtain ⟨q, hq⟩ := ha 2 (by decide)
  obtain ⟨r, hr⟩ := ha 3 (by decide)
  obtain ⟨x, y, z, hx, hy, hz, hsum⟩ := full_splitting hv ht hp hq hr
  obtain ⟨u, u', hu, hu', hxu, hwu, hcu, hwu', hcu'⟩ := remove_center_pair hv he hx
  obtain ⟨t, t', ht₀, ht', hyt, hwt, hct, hwt', hct'⟩ := remove_center_pair hv he hy
  obtain ⟨s, s', hs, hs', hzs, hws, hcs, hws', hcs'⟩ := remove_center_pair hv he hz
  have hid : v + v + (p + q + r) = (u + t + s) + (u' + t' + s') := by
    rw [hsum, hxu, hyt, hzs]
    abel
  have hA : weight m (p + q + r) = 2 * (p + q + r) (m 0) := by
    rw [weight_add, weight_add, hp.total (by decide), hq.total (by decide), hr.total (by decide)]
    simp [hp.2.2, hq.2.2, hr.2.2]
  have hS : weight m (u + t + s) = 2 * (u + t + s) (m 0) := by
    simp [weight_add, hwu, hwt, hws, hcu, hct, hcs]
  have hP : weight m (u' + t' + s') = 6 := by simp [weight_add, hwu', hwt', hws']
  intro a b hab
  by_cases h0 : a = 0
  · subst a
    exact ha b hab.symm
  by_cases h0' : b = 0
  · subst b
    obtain ⟨p', h⟩ := ha a hab
    exact ⟨p', h.1, h.2.1, fun j ↦ by simp [h.2.2, or_comm]⟩
  obtain ⟨d, hd⟩ := (by decide : ∀ a b : Fin 4, a ≠ b → a ≠ 0 → b ≠ 0 →
    ∃ d, ∀ j, j ≠ a → j ≠ b → j = 0 ∨ j = d) a b hab h0 h0'
  have hle := leaf_bound hv he ht hb ((hp.point.add hq.point).add hr.point)
    ((hu.add ht₀).add hs) ((hu'.add ht').add hs') hid hA hS hP d
  simp only [Pi.add_apply] at hle
  have hzero : u' (m d) = 0 ∨ t' (m d) = 0 ∨ s' (m d) = 0 := by
    have h1 : 0 ≤ u' (m d) := hu'.2 _
    have h2 : 0 ≤ t' (m d) := ht'.2 _
    have h3 : 0 ≤ s' (m d) := hs'.2 _
    omega
  rcases hzero with h | h | h
  · exact pair_of_weight_two hv he hab hd hu' hwu' hcu' h
  · exact pair_of_weight_two hv he hab hd ht' hwt' hct' h
  · exact pair_of_weight_two hv he hab hd hs' hws' hcs' h

/-- All pair witnesses distinguish the four coordinates. -/
theorem injective_of_all_pairs (ha : AllPairs V m) : Function.Injective m := by
  intro a b h
  by_contra hab
  obtain ⟨d, had, hbd⟩ := (by decide : ∀ a b : Fin 4, ∃ d, a ≠ d ∧ b ≠ d) a b
  obtain ⟨q, hq⟩ := ha a d had
  have h1 : q (m a) = 1 := by simp [hq.2.2]
  have h0 : q (m b) = 0 := by simp [hq.2.2, Ne.symm hab, hbd]
  rw [h, h0] at h1
  contradiction

end GroupOptimization.TrimodularIP.Neighbors
