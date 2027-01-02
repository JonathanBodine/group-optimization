import TrimodularIP.Sites.Orthogonal
import TrimodularIP.Sites.CliqueRestriction
import TrimodularIP.Sites.Minimum

/-!
# Appendix A, the auxiliary rows

The nonnegative integral representative of the sum of marks minus
twice mark i gives the vertices and the edges of the three-color
graph. We retain zero rows in the ambient space and ignore entries
that do not occur on any pair ray.
-/

set_option autoImplicit false
noncomputable section

namespace GroupOptimization.TrimodularIP.Sites

open Circuits Representatives Matrix Finset Function
open scoped Classical

variable {ι : Type} [Fintype ι] {V : Submodule ℝ (ι → ℝ)}

namespace Clique

variable {m : Fin 4 → ι} {i j k l : Fin 4} {p q r x : ι → ℤ}

omit [Fintype ι] in
theorem weight_three (h : Triangle V m i x) : weight m x = 3 := by
  simp [weight, h.2, Fin.sum_univ_succ]
  fin_cases i <;> decide

theorem lower (hv : UnitSpace V) (he : Excludes V m) (i : Fin 4)
    (hp : Circuit V p) (hn : 0 ≤ p) : 2 * p (m i) ≤ weight m p := by
  have h := coord_le_weight m hn i
  have hu := (abs_le.mp (hv.unit p hp (m i))).2
  have := (he p hp hn).1
  omega

structure Shade (V : Submodule ℝ (ι → ℝ)) (m : Fin 4 → ι) (i : Fin 4) (a : ι → ℤ) : Prop where
  pos : 0 ≤ a
  reads : ∀ x ∈ V, realVec a ⬝ᵥ x = (∑ j, x (m j)) - 2 * x (m i)

theorem shade_exists (hv : UnitSpace V) (he : Excludes V m) (i : Fin 4) :
    ∃ a, Shade V m i a := by
  let b : ι → ℤ := (∑ j, Pi.single (m j) 1) - Pi.single (m i) 2
  have eq (x : ι → ℝ) : realVec b ⬝ᵥ x = (∑ j, x (m j)) - 2 * x (m i) := by
    have es : realVec b = (∑ j, Pi.single (m j) 1) - Pi.single (m i) 2 := by
      ext e
      simp [b, Pi.single_apply]
    rw [es, sub_dotProduct, sum_dotProduct]
    simp
  have hp : ∀ q, Circuit V q → 0 ≤ q → 0 ≤ row (realVec b) (realVec q) := by
    intro q hq hn
    change 0 ≤ realVec b ⬝ᵥ realVec q
    rw [eq, sub_nonneg]
    simp only [realVec_apply]
    exact_mod_cast lower hv he i hq hn
  obtain ⟨a, ha, hh⟩ := integral_nonneg_dual hv.dual (b := b)
    (cone_nonneg hv.stable (row (realVec b)) hp)
  exact ⟨a, ha, fun x hx ↦ (hh x hx).trans (eq x)⟩

variable {a : ι → ℤ}

theorem Shade.eval (ha : Shade V m i a) (hx : realVec x ∈ V) :
    a ⬝ᵥ x = weight m x - 2 * x (m i) := by
  have := ha.reads _ hx
  rw [realVec_dot] at this
  simp only [realVec_apply] at this
  exact_mod_cast this

theorem Shade.bound (ha : Shade V m i a) (hx : 0 ≤ x) (e : ι) :
    a e * x e ≤ a ⬝ᵥ x :=
  single_le_sum (f := fun d ↦ a d * x d) (fun d _ ↦ mul_nonneg (ha.pos d) (hx d)) (mem_univ e)

theorem Shade.vanish (ha : Shade V m i a) (hx : ConePoint V x) (hz : weight m x = 2 * x (m i))
    (e : ι) (he : a e ≠ 0) : x e = 0 := by
  have h := ha.bound hx.2 e
  rw [ha.eval hx.1, hz, sub_self] at h
  exact (mul_eq_zero.mp (le_antisymm h (mul_nonneg (ha.pos e) (hx.2 e)))).resolve_left he

theorem omitted (hij : i ≠ j) (hjk : j ≠ k) (hki : k ≠ i) :
    ∃ l, Others l i j k := by
  exact (by unfold Others; decide : ∀ i j k : Fin 4, i ≠ j → j ≠ k → k ≠ i →
    ∃ l, Others l i j k) i j k hij hjk hki

/-- Edges of color k have both marks different from i and k. -/
def Avoid (V : Submodule ℝ (ι → ℝ)) (m : Fin 4 → ι) (i k : Fin 4) (q : ι → ℤ) : Prop :=
  Circuit V q ∧ 0 ≤ q ∧ weight m q = 2 ∧
    ∀ j, q (m j) = if j = i ∨ j = k then 0 else 1

theorem Avoid.point (h : Avoid V m i k q) : ConePoint V q := ⟨h.1.elementary.mem,h.2.1⟩

theorem Avoid.pair (h : Avoid V m i k q) (ho : Others k i j l) : PairRay V m j l q := by
  refine ⟨h.1,h.2.1,fun u ↦ ?_⟩
  rw [h.2.2.2]
  obtain ⟨hij,hjl,hli,hall⟩ := ho
  have := hall u
  split_ifs <;> grind

theorem avoid_color (hp : Circuit V p) (hn : 0 ≤ p)
    (hw : weight m p = 2) (hi : p (m i) = 0) (hv : UnitSpace V) :
    ∃ k, k ≠ i ∧ Avoid V m i k p := by
  let S := univ.filter fun j ↦ p (m j) = 0
  have hz : (∑ j, p (m j)) + (S.card : ℤ) = 4 := by
    rw [show (S.card : ℤ) = ∑ j, if p (m j) = 0 then (1 : ℤ) else 0 by
      rw [← sum_filter]; simp [S], ← sum_add_distrib]
    have hu (j : Fin 4) : p (m j) + (if p (m j) = 0 then 1 else 0) = 1 := by
      have := (abs_le.mp (hv.unit p hp (m j))).2
      have : 0 ≤ p (m j) := hn _
      split <;> omega
    simp [hu]
  unfold weight at hw
  obtain ⟨k, hs, hki⟩ := exists_mem_ne (s := S) (by omega) i
  have hei : i ∈ S := mem_filter.mpr ⟨mem_univ _,hi⟩
  have hS : S = {i,k} := (eq_of_subset_of_card_le (insert_subset hei (singleton_subset_iff.mpr hs)) (by rw [card_pair hki.symm]; omega)).symm
  refine ⟨k, hki, hp, hn, hw, fun j ↦ ?_⟩
  have hz' : p (m j) = 0 ↔ j = i ∨ j = k := by
    simpa [S] using (show j ∈ S ↔ j ∈ ({i,k} : Finset _) by rw [hS])
  have := (abs_le.mp (hv.unit p hp (m j))).2
  have : 0 ≤ p (m j) := hn _
  split <;> omega

theorem avoid_exists (ha : AllPairs V m) (hki : k ≠ i) : ∃ p, Avoid V m i k p := by
  obtain ⟨j,l,ho⟩ := (by unfold Others; decide : ∀ k i : Fin 4, k ≠ i →
    ∃ j l, Others k i j l) k i hki
  obtain ⟨p,hp⟩ := ha j l ho.2.1
  refine ⟨p,hp.1,hp.2.1,hp.total ho.2.1, fun u ↦ ?_⟩
  rw [hp.2.2]
  obtain ⟨hij,hjl,hli,hall⟩ := ho
  have := hall u
  split_ifs <;> grind


theorem split_off (hv : UnitSpace V) (he : Excludes V m) (ha : Shade V m i a)
    (hx : FullPoint V m x) :
    ∃ k p, k ≠ i ∧ Avoid V m i k p ∧ ∀ e, a e ≠ 0 → x e = p e := by
  obtain ⟨q,r,z,hq,hqn,hqw,hr,hrn,hrw,hz,hzw,eq,hmarks⟩ := perfect_matching hv he hx
  have aux (q r) (hq : Circuit V q) (hqn : 0 ≤ q) (hqw : weight m q = 2)
      (hi : q (m i) = 0) (hr : Circuit V r) (hrn : 0 ≤ r) (hrw : weight m r = 2)
      (hi' : r (m i) = 1) (heq : x = q + r + z) :
      ∃ k p, k ≠ i ∧ Avoid V m i k p ∧ ∀ e, a e ≠ 0 → x e = p e := by
    obtain ⟨k,hk,hp⟩ := avoid_color hq hqn hqw hi hv
    refine ⟨k,q,hk,hp,fun e h ↦ ?_⟩
    have hr0 := ha.vanish ⟨hr.elementary.mem,hrn⟩ (by omega : weight m r = 2 * r (m i)) e h
    have hz0 := ha.vanish hz (by rw [hzw, zero_marks hz.2 hzw]; simp) e h
    simp [heq,hr0,hz0]
  have h1 : 0 ≤ q (m i) := hqn _
  have h2 : 0 ≤ r (m i) := hrn _
  have h3 := hmarks i
  by_cases h : q (m i) = 0
  · exact aux q r hq hqn hqw h hr hrn hrw (by omega) eq
  · exact aux r q hr hrn hrw (by omega) hq hqn hqw (by omega) (by rw [add_comm r q]; exact eq)

/-- Any used coordinate of a pair avoiding i occurs with coefficient one.
The split distributes that coordinate between two triangles of value one. -/
theorem unit_coeff (hv : UnitSpace V) (hall : AllPairs V m) (ha : Shade V m i a)
    (hk : k ≠ i) (hp : Avoid V m i k p) (e : ι) (he : a e ≠ 0) (hne : p e ≠ 0) :
    a e = 1 := by
  obtain ⟨j,l,ho⟩ := (by unfold Others; decide : ∀ k i : Fin 4, k ≠ i →
    ∃ j l, Others k i j l) k i hk
  obtain ⟨q,hq⟩ := hall i j ho.1
  obtain ⟨r,hr⟩ := hall l i ho.2.2.1
  obtain ⟨x,y,hx,hy,hs⟩ := triangle_split hv ho hq (hp.pair ho) hr
  have hbound (w) (hw : Triangle V m k w) : a e * w e ≤ 1 := by
    have := ha.bound hw.1.2 e
    rw [ha.eval hw.1.1, weight_three hw, hw.2, ite_eq_right hk.symm] at this
    exact this
  have h : 0 < x e ∨ 0 < y e := by
    have hsum := congrFun hs e
    simp only [Pi.add_apply] at hsum
    have hq' : 0 ≤ q e := hq.2.1 _
    have hr' : 0 ≤ r e := hr.2.1 _
    have hp' : 0 ≤ p e := hp.2.1 _
    omega
  have ha' : 0 ≤ a e := ha.pos _
  rcases h with h | h
  · have := (le_mul_of_one_le_right ha' (show 1 ≤ x e from h)).trans (hbound x hx)
    omega
  · have := (le_mul_of_one_le_right ha' (show 1 ≤ y e from h)).trans (hbound y hy)
    omega

end Clique
end GroupOptimization.TrimodularIP.Sites
