import TrimodularIP.Linkage.CostPath
import TrimodularIP.Linkage.Refine

/-! # A single lift-tie hyperplane exposes parallel unit edges -/
noncomputable section
namespace GroupOptimization.TrimodularIP.Linkage

open Circuits Representatives Sites Sites.Projection Matrix Finset Function
open scoped Classical

variable {ι κ : Type} [Fintype ι] {n : ℕ} {D : Matrix ι (Fin n) ℤ}
  {F : Matrix κ (Fin n) ℝ} {γ : Fin n → ℤ} {I : Finset ι}
  {x y u v z : Fin n → ℝ} {i j : ι} {f g : Form n}
  {h : LocalData D F γ I}

theorem Best.tie_eq (hx : Best D I f i x) (hy : Best D I f i y) (H : LocalData D F γ I) :
    f x = f y :=
  le_antisymm (hx.2 y (hy.mem H)) (hy.2 x (hx.mem H))

theorem Best.unit_change (hx : Best D I f i x) (hy : Best D I f i y)
    (H : LocalData D F γ I) (hi : i ∈ I) (hne : x ≠ y) :
    ∃ k, position D k x = 0 ∧ position D k y = 1 := by
  by_contra! hn
  have e := (pivot_lift H hi hx.1).eq (y := y) (fun k hk ↦ by
    have hbit : position D k y = 0 ∨ position D k y = 1 := by
      obtain ⟨r,hr,rfl⟩ := hy.1
      exact position_bit H.rows hr.1 k
    exact hbit.resolve_right (hn k hk))
  rw [(pivot_lift H hi hy.1).1,one_smul] at e
  exact hne e.symm

theorem SimpleTies.parallel (ht : SimpleTies (liftTieSet D I h) f)
    (hi : i ∈ I) (hj : j ∈ I) (hx : Best D I f i x) (hy : Best D I f i y)
    (hu : Best D I f j u) (hv : Best D I f j v) (hn : x ≠ y) (hm : u ≠ v) :
    ∃ s : ℝ, v - u = s • (y - x) := by
  apply ht (y-x) ((mem_liftTieSet h).mpr ⟨i,hi,y,hy.1,x,hx.1,hn.symm,rfl⟩)
    (v-u) ((mem_liftTieSet h).mpr ⟨j,hj,v,hv.1,u,hu.1,hm.symm,rfl⟩)
  · rw [map_sub,hy.tie_eq hx h,sub_self]
  · rw [map_sub,hv.tie_eq hu h,sub_self]

theorem SimpleTies.same_step (ht : SimpleTies (liftTieSet D I h) f)
    (hi : i ∈ I) (hj : j ∈ I) (hx : Best D I f i x) (hy : Best D I f i y)
    (hu : Best D I f j u) (hv : Best D I f j v)
    (hxy : g y < g x) (huv : g v < g u) : y - x = v - u := by
  have hn : x ≠ y := fun e ↦ hxy.ne (congrArg g e.symm)
  have hm : u ≠ v := fun e ↦ huv.ne (congrArg g e.symm)
  obtain ⟨s,he⟩ := ht.parallel hi hj hx hy hu hv hn hm
  have hpos : 0 < s := by
    have e := congrArg g he
    rw [map_smul,map_sub,map_sub,smul_eq_mul] at e
    by_contra! hs
    exact (sub_neg.mpr huv).not_ge (e.symm ▸ mul_nonneg_of_nonpos_of_nonpos hs
      (sub_nonpos.mpr hxy.le))
  obtain ⟨k,hxk,hyk⟩ := hx.unit_change hy h hi hn
  have e := congrArg (position D k) he
  rw [map_smul,map_sub,map_sub,hxk,hyk,sub_zero,smul_eq_mul,mul_one] at e
  have hs : s = 1 := by
    obtain ⟨a,ha,rfl⟩ := hu.1
    obtain ⟨b,hb,rfl⟩ := hv.1
    rcases position_bit h.rows ha.1 k with hu'|hu' <;>
      rcases position_bit h.rows hb.1 k with hv'|hv' <;> linarith
  rwa [hs,one_smul,eq_comm] at he

theorem SimpleTies.endpoints (ht : SimpleTies (liftTieSet D I h) f)
    (hi : i ∈ I) (hx : Best D I f i x) (hy : Best D I f i y)
    (hne : x ≠ y) (hz : Best D I f i z) : z = x ∨ z = y := by
  by_cases e : z = x
  · exact .inl e
  obtain ⟨s,hs⟩ := ht.parallel hi hi hx hy hx hz hne (Ne.symm e)
  obtain ⟨k,hxk,hyk⟩ := hx.unit_change hy h hi hne
  have he := congrArg (position D k) hs
  rw [map_smul,map_sub,map_sub,hxk,hyk,sub_zero,sub_zero,smul_eq_mul,mul_one] at he
  obtain ⟨r,hr,rfl⟩ := hz.1
  rcases position_bit h.rows hr.1 k with h0|h1
  · rw [← he,h0,zero_smul] at hs
    exact .inl (sub_eq_zero.mp hs)
  rw [← he,h1,one_smul] at hs
  exact .inr (sub_left_inj.mp hs)

/-- At a simple tie the entire exposed face of the unit fiber is the
closed segment between the two distinct minimizing lifts. -/
theorem SimpleTies.edge (ht : SimpleTies (liftTieSet D I h) f)
    (hp : PositiveOnE D I f) (hi : i ∈ I) (hx : Best D I f i x) (hy : Best D I f i y)
    (hne : x ≠ y) : {z ∈ fiber D I {i} | f z = f x} = segment ℝ x y := by
  let C := {z ∈ fiber D I {i} | f z = f x → z ∈ segment ℝ x y}
  have hc : Convex ℝ C := by
    rintro u ⟨hu,hmu⟩ v ⟨hv,hmv⟩ a b ha hb hab
    refine ⟨convex_fiber D I {i} hu hv ha hb hab,?_⟩
    rcases ha.eq_or_lt with rfl | ha
    · simpa [show b = 1 by simpa using hab] using hmv
    rcases hb.eq_or_lt with rfl | hb
    · simpa [show a = 1 by simpa using hab] using hmu
    intro e
    rw [map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul] at e
    have hu' := hx.2 u hu
    have hv' := hx.2 v hv
    have hsum := congrArg (fun c : ℝ ↦ c * f x) hab
    refine convex_segment x y (hmu ?_) (hmv ?_) ha.le hb.le hab
    · by_contra hn
      nlinarith [mul_pos ha (sub_pos.mpr (hu'.lt_of_ne (Ne.symm hn))),
        mul_nonneg hb.le (sub_nonneg.mpr hv')]
    · by_contra hn
      nlinarith [mul_pos hb (sub_pos.mpr (hv'.lt_of_ne (Ne.symm hn))),
        mul_nonneg ha.le (sub_nonneg.mpr hu')]
  have hs : convexHull ℝ (Lifts D I i) ⊆ C := by
    apply convexHull_min _ hc
    intro z hz
    refine ⟨hull_subset h i (subset_convexHull ℝ _ hz),fun e ↦ ?_⟩
    have hz' : Best D I f i z := ⟨hz,by rw [e]; exact hx.2⟩
    rcases ht.endpoints hi hx hy hne hz' with rfl|rfl
    · exact left_mem_segment ℝ _ _
    exact right_mem_segment ℝ _ _
  ext z
  constructor
  · rintro ⟨hz,he⟩
    have hm : NoMulti D I {i} := fun _ _ hsub ↦ (card_le_card hsub).trans (by simp)
    obtain ⟨w,hw,q,hq,eq⟩ := (minkowski h (singleton_subset_iff.mpr hi) hm).mp hz
    rw [sum_singleton] at eq
    subst z
    obtain ⟨hu,hu'⟩ := hs (hq i (mem_singleton_self _))
    rw [map_add] at he
    have hw' : w = 0 := by
      by_contra hn
      linarith [hp w hw hn,hx.2 _ hu]
    simpa [hw'] using hu' (by simpa [hw'] using he)
  rintro ⟨a,b,ha,hb,hab,rfl⟩
  refine ⟨convex_fiber D I {i} (hx.mem h) (hy.mem h) ha hb hab,?_⟩
  rw [map_add,map_smul,map_smul,hy.tie_eq hx h,← add_smul,hab,one_smul]

end GroupOptimization.TrimodularIP.Linkage
