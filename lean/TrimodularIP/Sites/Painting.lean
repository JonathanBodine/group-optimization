import TrimodularIP.Sites.Shade
import TrimodularIP.Sites.ColoredGraph

/-!
# The colored graph on an auxiliary row

Deleting one color imposes a single equality on a coordinate face.
Rounding half the auxiliary row there produces a two-coloring of the
remaining edges. This replaces the odd-cycle argument in Appendix A.
-/

set_option autoImplicit false
noncomputable section

namespace GroupOptimization.TrimodularIP.Sites

open Circuits Representatives Matrix Finset Function
open scoped Classical

variable {ι : Type} [Fintype ι] {V : Submodule ℝ (ι → ℝ)}

namespace Clique

variable {m : Fin 4 → ι} {i j k l : Fin 4} {p q r x a : ι → ℤ}

abbrev Vert (V : Submodule ℝ (ι → ℝ)) (a : ι → ℤ) :=
  {e : ι // a e ≠ 0 ∧ ∃ q, Circuit V q ∧ q e ≠ 0}

abbrev Col (i : Fin 4) := {k : Fin 4 // k ≠ i}

theorem col_card (i : Fin 4) : Fintype.card (Col i) = 3 := by
  simp [Col, Fintype.card_subtype_compl]

structure Ends (p : ι → ℤ) (u v : Vert V a) : Prop where
  ne : u ≠ v
  left : p u = 1
  right : p v = 1
  off : ∀ e, a e ≠ 0 → p e ≠ 0 → e = u.val ∨ e = v.val

variable {u v : Vert V a}

theorem Ends.symm (h : Ends p u v) : Ends p v u :=
  ⟨h.ne.symm,h.right,h.left,fun e he hp ↦ (h.off e he hp).symm⟩

theorem Ends.dot (h : Ends p u v) {b : ι → ℤ} (hb : ∀ e, a e = 0 → b e = 0) :
    b ⬝ᵥ p = b u + b v := by
  have hne : u.val ≠ v.val := fun he ↦ h.ne (Subtype.ext he)
  unfold dotProduct
  rw [← sum_subset (subset_univ ({u.val,v.val} : Finset ι)) ?_,sum_pair hne,h.left,h.right]
  · simp
  intro e _ he
  simp only [mem_insert,mem_singleton] at he
  by_cases hz : a e = 0
  · simp [hb e hz]
  · simp [show p e = 0 by by_contra hn; exact he (h.off e hz hn)]

theorem ends_exist (hv : UnitSpace V) (hall : AllPairs V m) (ha : Shade V m i a)
    (hk : k ≠ i) (hp : Avoid V m i k p) : ∃ u v : Vert V a, Ends p u v := by
  let S := univ.filter fun e ↦ a e ≠ 0 ∧ p e ≠ 0
  have hread (e : ι) (he : e ∈ S) : p e = 1 := by
    have := (mem_filter.mp he).2.2
    have := (abs_le.mp (hv.unit _ hp.1 e)).2
    have : 0 ≤ p e := hp.2.1 _
    omega
  have hcard : (S.card : ℤ) = 2 := by
    have h := ha.eval hp.1.elementary.mem
    rw [hp.2.2.1,hp.2.2.2,ite_eq_left (.inl rfl),mul_zero,sub_zero] at h
    rw [← h, dotProduct, ← sum_subset (subset_univ S) ?_]
    · rw [sum_congr rfl (g := fun _ ↦ (1 : ℤ)) (fun e he ↦ by
        have hs := (mem_filter.mp he).2
        rw [unit_coeff hv hall ha hk hp e hs.1 hs.2,hread e he,mul_one])]
      simp
    intro e _ he
    by_cases hz : a e = 0
    · simp [hz]
    · simp [show p e = 0 by by_contra hn; exact he (mem_filter.mpr ⟨mem_univ _,hz,hn⟩)]
  have hvtx (e : ι) (he : e ∈ S) : a e ≠ 0 ∧ ∃ q, Circuit V q ∧ q e ≠ 0 :=
    ⟨(mem_filter.mp he).2.1,p,hp.1,(mem_filter.mp he).2.2⟩
  obtain ⟨u,v,hne,hs⟩ := card_eq_two.mp (show S.card = 2 by omega)
  have hu : u ∈ S := by simp [hs]
  have hv' : v ∈ S := by simp [hs]
  refine ⟨⟨u,hvtx u hu⟩, ⟨v,hvtx v hv'⟩,
    fun h ↦ hne (congrArg Subtype.val h), hread u hu,hread v hv',fun e he hne ↦ ?_⟩
  have h : e ∈ S := mem_filter.mpr ⟨mem_univ _,he,hne⟩
  simpa only [hs,mem_insert,mem_singleton] using h

def PaintEdge (V : Submodule ℝ (ι → ℝ)) (m : Fin 4 → ι) (i : Fin 4) (a : ι → ℤ)
    (k : Col i) (u v : Vert V a) : Prop := ∃ p, Avoid V m i k p ∧ Ends p u v

theorem required (hall : AllPairs V m) (ha : Shade V m i a) (hm : Mandatory V m)
    (z : Vert V a) : ∃ k, ∀ u v, PaintEdge V m i a k u v → z = u ∨ z = v := by
  obtain ⟨j,l,hjl,hpair⟩ := hm z z.property.2
  obtain ⟨p,hp⟩ := hall _ _ hjl
  have hi : ¬ (i = j ∨ i = l) := by
    intro h
    exact hpair p hp (ha.vanish hp.point (by rw [hp.total hjl,hp.2.2,ite_eq_left h];decide)
      z z.property.1)
  obtain ⟨k,ho⟩ := omitted (not_or.mp hi).1 hjl (Ne.symm (not_or.mp hi).2)
  have hk : k ≠ i := ((ho.2.2.2 i).mp (.inl rfl)).symm
  refine ⟨⟨k,hk⟩,fun u v h ↦ ?_⟩
  obtain ⟨q,hq,he⟩ := h
  exact (he.off z z.property.1 (hpair _ (hq.pair ho))).imp Subtype.ext Subtype.ext

/-- On the coordinate face where the k-th auxiliary row vanishes,
half of the i-th auxiliary row represents an integral functional. -/
theorem two_colors (hv : UnitSpace V) (he : Excludes V m)
    (ha : Shade V m i a) (k : Col i) :
    ∃ f : Vert V a → Bool, ∀ d, d ≠ k → ∀ u v, PaintEdge V m i a d u v → f u ≠ f v := by
  obtain ⟨b,hb⟩ := shade_exists hv he k.val
  let S := {e | b e = 0}
  let y := (2 : ℝ)⁻¹ • realVec a
  let t : ι → ℤ := Pi.single (m k) 1 - Pi.single (m i) 1
  have hrow (w) (hw : w ∈ inside V S) : y ⬝ᵥ w = realVec t ⬝ᵥ w := by
    obtain ⟨hw,hs⟩ := mem_inside.mp hw
    have hz : realVec b ⬝ᵥ w = 0 := by
      apply sum_eq_zero
      intro e _
      by_cases hn : w e = 0
      · simp [hn]
      · simp [show b e = 0 from hs hn]
    rw [hb.reads _ hw] at hz
    have ht : realVec t = Pi.single (m k) 1 - Pi.single (m i) 1 := by
      ext e
      simp [t,Pi.single_apply]
    rw [smul_dotProduct, smul_eq_mul, ha.reads _ hw, ht, sub_dotProduct,
      single_dotProduct, single_dotProduct]
    linarith
  obtain ⟨r,hr,hbox,_⟩ := round_row (unit_inside hv S).dual hrow 0
  have rz (e : ι) (h : a e = 0) : r e = 0 := by
    have := hbox e
    simp [y,h] at this
    omega
  refine ⟨fun u ↦ decide (r u = 1),fun d hd u v h ↦ ?_⟩
  obtain ⟨p,hp,huv⟩ := h
  have hdk : k.val ≠ d.val := fun h ↦ hd (Subtype.ext h.symm)
  have hpk : p (m k) = 1 := by rw [hp.2.2.2,ite_eq_right (not_or.mpr ⟨k.property,hdk⟩)]
  have hpi : p (m i) = 0 := by simp [hp.2.2.2]
  have hpS : realVec p ∈ inside V S := by
    refine mem_inside.mpr ⟨hp.1.elementary.mem, fun e he ↦ ?_⟩
    change b e = 0
    by_contra hn
    have := hb.vanish hp.point (by rw [hp.2.2.1,hpk];decide) e hn
    exact he (by simp [this])
  have hrs := hr _ hpS
  rw [realVec_dot,realVec_dot,Int.cast_inj,huv.dot rz] at hrs
  simp [t,sub_dotProduct,hpk,hpi] at hrs
  have hrp (e : ι) : 0 ≤ r e := (Int.floor_nonneg.mpr (by
    simp only [y,Pi.smul_apply,smul_eq_mul,realVec_apply]
    exact mul_nonneg (by norm_num) (by exact_mod_cast (show 0 ≤ a e from ha.pos e)))).trans
      (hbox e).1
  have := hrp u
  have := hrp v
  simp
  omega


/-- A bipartition would halve the integral auxiliary row on each
pair and hence on every full vector. The invariant on triangles
then requires half an odd integer. -/
theorem no_paint (hv : UnitSpace V) (hall : AllPairs V m) (he : Excludes V m)
    (ha : Shade V m i a) : ¬ ∃ f : Vert V a → Bool,
      ∀ k u v, PaintEdge V m i a k u v → f u ≠ f v := by
  rintro ⟨f,hf⟩
  let b : ι → ℤ := fun e ↦ if h : a e ≠ 0 ∧ ∃ q, Circuit V q ∧ q e ≠ 0 then
      if f ⟨e,h⟩ then 1 else 0 else 0
  have be (u : Vert V a) : b u = if f u then 1 else 0 := by
    simp only [b,dite_eq_left u.property]
  have bz (e : ι) (h : a e = 0) : b e = 0 := by simp [b,h]
  let F : (ι → ℤ) →+ ℤ := {
    toFun := fun w ↦ 2 * (b ⬝ᵥ w) - a ⬝ᵥ w
    map_zero' := by simp
    map_add' := by intros; simp only [dotProduct_add]; ring }
  have read (w : ι → ℤ) : F w = 2 * (b ⬝ᵥ w) - a ⬝ᵥ w := rfl
  have avoid (k : Fin 4) (hk : k ≠ i) (p) (hp : Avoid V m i k p) : F p = 0 := by
    obtain ⟨u,v,huv⟩ := ends_exist hv hall ha hk hp
    have hc := hf ⟨k,hk⟩ _ _ ⟨p,hp,huv⟩
    rw [read,huv.dot bz,be,be,ha.eval hp.1.elementary.mem,hp.2.2.1,hp.2.2.2]
    cases hx : f u <;> cases hy : f v <;> simp_all only [ne_eq,not_true_eq_false,
      Bool.false_eq_true,ite_true,ite_false,true_or] <;> decide
  have hfull (x) (hx : FullPoint V m x) : F x = 0 := by
    obtain ⟨k,p,hk,hp,hs⟩ := split_off hv he ha hx
    have eq (c : ι → ℤ) (hc : ∀ e, a e = 0 → c e = 0) : c ⬝ᵥ x = c ⬝ᵥ p := by
      refine sum_congr rfl fun e _ ↦ ?_
      by_cases hz : a e = 0
      · simp [hc e hz]
      · rw [hs _ hz]
    rw [read,eq b bz,eq a (fun _ ↦ id)]
    exact avoid k hk p hp
  have pair (p) (hp : Circuit V p) (hn : 0 ≤ p) (hw : weight m p = 2) : F p = 0 := by
    by_cases hz : p (m i) = 0
    · obtain ⟨k,hk,h⟩ := avoid_color hp hn hw hz hv
      exact avoid k hk p h
    have h0 : 0 ≤ p (m i) := hn _
    have := (abs_le.mp (hv.unit p hp (m i))).2
    have hpi : weight m p = 2 * p (m i) := by omega
    have heq : b ⬝ᵥ p = 0 := by
      apply sum_eq_zero
      intro e _
      by_cases h : a e = 0
      · simp [bz e h]
      · simp [ha.vanish ⟨hp.elementary.mem,hn⟩ hpi e h]
    rw [read,heq,ha.eval hp.elementary.mem,hpi];ring
  obtain ⟨k,hk⟩ := exists_ne i
  obtain ⟨p,hp⟩ := triangle_exists hv hall k
  obtain ⟨j,l,t,ho⟩ := others k
  obtain ⟨q,hq⟩ := hall j l ho.1
  obtain ⟨r,hr⟩ := hall l t ho.2.1
  obtain ⟨s,hs⟩ := hall t j ho.2.2.1
  have h := triangle_identity hv hall F hfull ho hq hr hs hp
  rw [pair _ hq.1 hq.2.1 (hq.total ho.1),pair _ hr.1 hr.2.1 (hr.total ho.2.1),
    pair _ hs.1 hs.2.1 (hs.total ho.2.2.1),read,ha.eval hp.1.1,weight_three hp,
    hp.2,ite_eq_right hk.symm] at h
  omega

theorem opposite_vertex (hv : UnitSpace V) (hall : AllPairs V m) (he : Excludes V m)
    (hm : Mandatory V m) (ha : Shade V m i a) (j : Col i) :
    ∃ z : Vert V a, ∀ k, k ≠ i → ∀ p, Avoid V m i k p →
      p z = if k = j.val then 0 else 1 := by
  let G : Paint (Vert V a) (Col i) := {
    edge := PaintEdge V m i a
    symm := by rintro _ _ _ ⟨p,hp,h⟩; exact ⟨p,hp,h.symm⟩
    ne := by rintro _ _ _ ⟨_,_,h⟩; exact h.ne
    used := by
      intro k
      obtain ⟨p,hp⟩ := avoid_exists hall k.property
      obtain ⟨u,v,h⟩ := ends_exist hv hall ha k.property hp
      exact ⟨u,v,p,hp,h⟩
    required := required hall ha hm
    two := two_colors hv he ha
    odd := no_paint hv hall he ha }
  obtain ⟨z,hz⟩ := G.opposite (col_card _) j
  refine ⟨z,fun k hk p hp ↦ ?_⟩
  obtain ⟨u,v,h⟩ := ends_exist hv hall ha hk hp
  have hh := hz ⟨k,hk⟩ u v ⟨p,hp,h⟩
  split
  · next h' =>
    by_contra hn
    exact (hh.mp ((h.off z z.property.1 hn).imp Subtype.ext Subtype.ext)) (Subtype.ext h')
  · next h' =>
    rcases hh.mpr (fun h ↦ h' (congrArg Subtype.val h)) with rfl | rfl
    · exact h.left
    · exact h.right

end Clique
end GroupOptimization.TrimodularIP.Sites
