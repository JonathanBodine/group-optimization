import TrimodularIP.Caps.Private
import TrimodularIP.Caps.Bound
import TrimodularIP.Linkage.Drop
import TrimodularIP.Linkage.IntegralCorner

/-! # A simultaneous minimum on a fiber with one heavy site (Claim 7.H) -/

set_option autoImplicit false
noncomputable section

namespace GroupOptimization.TrimodularIP.Caps

open Circuits Representatives Sites Sites.Projection Linkage Matrix Finset Function
open scoped Classical

variable {ι κ τ : Type} [Fintype ι] {n : ℕ} {D : Matrix ι (Fin n) ℤ}
  {F : Matrix κ (Fin n) ℝ} {γ : Fin n → ℤ} {I J S T : Finset ι}
  {u : τ → Fin n → ℝ} {x y z d : Fin n → ℝ}

open Filter Topology

variable {P : Form n} {i j k : ι} {r s : κ} {w : ι → ℝ}

/-- A small perturbation preserving optimality on every site fiber.
There are only finitely many sets of zero positions. -/
theorem optimalCorner (h : LocalData D F γ I) (hf : Free D I P)
    (hw : ∀ i ∈ I, 0 ≤ w i) :
    ∃ x, 0 ≤ realMat D *ᵥ x ∧ Over D I x w ∧ Corner D I x ∧ Optimal D I P x := by
  obtain ⟨c,hg,hc,_⟩ := genericLifts h hf
  let N (Z : Set ι) (g : Form n) := ∀ d ∈ kernel D I,
    (∀ i ∈ Z, 0 ≤ position D i d) → 0 ≤ g d
  have ev (Z : Set ι) : ∀ᶠ t : ℝ in 𝓝[>] 0, N Z (P + t • c) → N Z P := by
    by_cases hp : N Z P
    · exact Eventually.of_forall fun _ _ ↦ hp
    unfold N at hp
    push Not at hp
    obtain ⟨d,hd,hn,hp⟩ := hp
    filter_upwards [small_change d P c (Iio_mem_nhds hp)] with t ht hb
    exact ((not_lt_of_ge (hb d hd hn)) ht).elim
  obtain ⟨t,⟨ht,hr⟩,ht'⟩ := (((eventually_all.mpr ev).and (hg.change P)).and
    self_mem_nhdsWithin).exists
  have hp : Free D I (P + t • c) := fun y hy ↦ add_nonneg (hf _ hy)
    (mul_nonneg (show 0 < t from ht').le (hc _ hy))
  obtain ⟨y,hy,ho⟩ := over_exists h hw
  obtain ⟨x,b,he,hx,hb,_,hd,hz⟩ := fiberPrices hp hy
  have hu : Optimal D I (P + t • c) x := by
    intro z hn hm
    have e := hd _ hm
    rw [mulVec_sub,dotProduct_sub,hz,sub_zero,map_sub] at e
    exact sub_nonneg.mp (e ▸ show 0 ≤ b ⬝ᵥ (realMat D *ᵥ z) from
      Finset.sum_nonneg fun i _ ↦ mul_nonneg (hb i) (hn i))
  refine ⟨x,hx,?_,hu.corner hr hx,?_⟩
  · intro i hi
    have := mem_kernel.mp he _ hi
    rw [mulVec_sub,Pi.sub_apply,sub_eq_zero] at this
    exact this.trans (ho _ hi)
  intro z hn hm
  have hc' := ht {i | position D i x = 0} (fun _ hd hz ↦ hu.tangent hx hd hz) _ hm
    (fun i hi ↦ by rw [map_sub,show position D i x = 0 from hi,sub_zero]; exact hn i)
  rwa [map_sub,sub_nonneg] at hc'

private theorem heavyRay (h : LocalData D F γ I) (hk : k ∈ I)
    {q : Fin n → ℤ} (hq : PositionRay D q)
    (ha : wt D (I.erase k) (realVec q) < position D k (realVec q)) :
    realVec q ∈ Lifts D I k := by
  have hn := hq.nonneg
  rw [wt_eval] at ha
  have hp : 0 < position D k (realVec q) :=
    lt_of_le_of_lt (Finset.sum_nonneg fun j _ ↦ hn j) ha
  have hv := (position_bit h.rows hq k).resolve_left hp.ne'
  have hfoot : footprint D I q = {k} := by
    ext i
    rw [mem_singleton]
    constructor
    · intro hi
      by_contra he
      have h1 : position D i (realVec q) = 1 := by
        rw [position_apply,reading_bit h hq (mem_footprint.mp hi).1,bit,ite_eq_left hi]
      have hle := single_le_sum (f := fun j ↦ position D j (realVec q))
        (fun j _ ↦ hn j) (mem_erase.mpr ⟨he,(mem_footprint.mp hi).1⟩)
      exact ha.not_ge (hv.trans h1.symm ▸ hle)
    rintro rfl
    by_contra hi
    rw [position_apply,reading_bit h hq hk,bit,ite_eq_right hi] at hv
    norm_num at hv
  exact ⟨q,⟨hq,hfoot⟩,rfl⟩

/-- Count the rays using k, with multiplicity. Each ray using any
other site contributes at least one to the total at those sites. -/
theorem heavyCounts (h : LocalData D F γ I) (k : ι) (l : Multiset (Fin n → ℤ))
    (hl : ∀ q ∈ l, PositionRay D q) :
    ((l.filter fun q ↦ position D k (realVec q) = 1).card : ℝ) =
      position D k (realVec l.sum) ∧
    ((l.filter fun q ↦ 0 < wt D (I.erase k) (realVec q)).card : ℝ) ≤
      wt D (I.erase k) (realVec l.sum) := by
  induction l using Multiset.induction_on with
  | empty => simp
  | cons q l ih =>
    obtain ⟨ha,hb⟩ := ih fun a ha ↦ hl a (Multiset.mem_cons_of_mem ha)
    have hq := hl q (Multiset.mem_cons_self _ _)
    rw [Multiset.sum_cons,realVecAdd,map_add,map_add]
    constructor
    · rcases position_bit h.rows hq k with e|e <;> simp [e,ha,add_comm]
    have hw : wt D (I.erase k) (realVec q) = 0 ∨ 1 ≤ wt D (I.erase k) (realVec q) := by
      rw [wt_eval]
      by_cases he : ∀ i ∈ I.erase k, position D i (realVec q) = 0
      · exact Or.inl (sum_eq_zero he)
      push Not at he
      obtain ⟨i,hi,he⟩ := he
      exact Or.inr (((position_bit h.rows hq i).resolve_left he).ge.trans
        (single_le_sum (f := fun j ↦ position D j (realVec q)) (fun j _ ↦ hq.nonneg j) hi))
    rcases hw with e|e
    · simpa [e] using hb
    have hp : 0 < wt D (I.erase k) (realVec q) := by linarith
    simp [hp]
    linarith

/-- For integral prescribed readings the corner is an integral sum of
rays. In Claim 7.H four summands use k and at most three use other sites. -/
theorem heavyLiftIntegral (h : LocalData D F γ I) (hk : k ∈ I)
    (hx : 0 ≤ realMat D *ᵥ x) (he : Over D I x w) (hv : Corner D I x)
    (hi : ∀ i ∈ I, ∃ m : ℤ, w i = m) (hw : wt D (I.erase k) x < position D k x) :
    ∃ u ∈ Lifts D I k, Below D u x := by
  obtain ⟨z,rfl⟩ := hv.integral h.rows.rounding h.rows.tu he hi
  obtain ⟨l,hl,rfl⟩ := decomposePositionVector h.rows.rounding h.rows.tu hx
  obtain ⟨hc,ho⟩ := heavyCounts h k l hl
  have ex : ∃ q ∈ l, position D k (realVec q) = 1 ∧ ¬ 0 < wt D (I.erase k) (realVec q) := by
    by_contra! hn
    let a := l.filter fun q ↦ position D k (realVec q) = 1
    let p := fun q ↦ 0 < wt D (I.erase k) (realVec q)
    have heq : a.filter p = a := Multiset.filter_eq_self.mpr fun q hq ↦
      hn q (Multiset.mem_filter.mp hq).1 (Multiset.mem_filter.mp hq).2
    have hle : a.card ≤ (l.filter p).card := by
      rw [← heq]
      exact Multiset.card_le_card (Multiset.filter_le_filter p (Multiset.filter_le _ _))
    apply hw.not_ge
    rw [← hc]
    exact le_trans (by exact_mod_cast hle) ho
  obtain ⟨q,hq,hk',hzero⟩ := ex
  exact ⟨_,heavyRay h hk (hl q hq) (by linarith), (positionRaySum_face hl hq).2⟩

/-- A conic decomposition suffices. If the k-reading exceeds the sum
of the others, some contributing ray is a k-lift. -/
theorem heavyLift (h : LocalData D F γ I) (hk : k ∈ I) (hx : 0 ≤ realMat D *ᵥ x)
    (hw : wt D (I.erase k) x < position D k x) :
    ∃ u ∈ Lifts D I k, Below D u x := by
  obtain ⟨m,r,w,_,hr,he⟩ := decomposePositionReal h.rows.rounding hx
  have ex : ∃ a, wt D (I.erase k) (realVec (r a)) < position D k (realVec (r a)) := by
    by_contra! hn
    apply hw.not_ge
    rw [← he,map_sum,map_sum]
    refine sum_le_sum fun a _ ↦ ?_
    rw [map_smul,map_smul,smul_eq_mul,smul_eq_mul]
    exact mul_le_mul_of_nonneg_left (hn a) (hr a).2.le
  obtain ⟨a,ha⟩ := ex
  refine ⟨_,heavyRay h hk (hr a).1 ha,fun i hi ↦ ?_⟩
  rw [← he,map_sum] at hi
  have ht (j) (_ : j ∈ univ) : 0 ≤ position D i (w j • realVec (r j)) := by
    rw [map_smul,smul_eq_mul]
    exact mul_nonneg (hr j).2.le ((hr j).1.nonneg i)
  have hh := (sum_eq_zero_iff_of_nonneg ht).mp hi a (mem_univ _)
  rw [map_smul,smul_eq_mul] at hh
  exact (mul_eq_zero.mp hh).resolve_left (hr a).2.ne'

theorem separateOptimal (h : LocalData D F γ I) (hx : 0 ≤ realMat D *ᵥ x)
    (hv : Corner D I x) (hy : y ∈ Lifts D I k) (hb : Below D y x)
    (hk : k ∈ I) (hr : Through D F I r k) (hs : Through D F I s k)
    (ho : Optimal D I (centered F r + centered F s) x) :
    Optimal D I (centered F r) x := by
  intro z hz hm
  by_contra! hn
  have hd : Down D I x (centered F r) :=
    ⟨z-x,hm,fun i hi ↦ by rw [map_sub,hi,sub_zero];exact hz i,by rw [map_sub,sub_neg];exact hn⟩
  obtain ⟨d,ht,hl⟩ := hd.at_turn hv
  have hp := ho.tangent hx ht.kernel ht.tangent
  rw [LinearMap.add_apply] at hp
  have hr' := (ht.ternary h r).resolve_right (by rintro (e|e) <;> linarith)
  have hs' : centered F s d = 1 := by
    rcases ht.ternary h s with e|e|e <;> linarith
  exact ht.not_opposite h hk hy hb (universalLift hr hy) (universalLift hs hy) hr' hs'

private theorem heavyOptimalWith (h : LocalData D F γ I) (hk : k ∈ I)
    (fr : Free D I (centered F r)) (fs : Free D I (centered F s))
    (hr : Through D F I r k) (hs : Through D F I s k) (hw : ∀ i ∈ I, 0 ≤ w i)
    (lift : ∀ x, 0 ≤ realMat D *ᵥ x → Over D I x w → Corner D I x →
      wt D (I.erase k) x < position D k x → ∃ u ∈ Lifts D I k, Below D u x)
    (hw' : (∑ j ∈ I.erase k, w j) < w k) :
    ∃ x y, 0 ≤ realMat D *ᵥ x ∧ Over D I x w ∧ Corner D I x ∧
      y ∈ Lifts D I k ∧ Below D y x ∧ Optimal D I (centered F r) x ∧ Optimal D I (centered F s) x := by
  have hf : Free D I (centered F r + centered F s) :=
    fun z hz ↦ add_nonneg (fr _ hz) (fs _ hz)
  obtain ⟨x,hx,he,hv,ho⟩ := optimalCorner h hf hw
  have hu : wt D (I.erase k) x < position D k x := by
    rw [wt_eval,position_apply,he k hk]
    exact lt_of_eq_of_lt (sum_congr rfl (fun j hj ↦ he j (mem_erase.mp hj).2)) hw'
  obtain ⟨y,hy,hb⟩ := lift x hx he hv hu
  exact ⟨x,y,hx,he,hv,hy,hb,separateOptimal h hx hv hy hb hk hr hs ho,
    separateOptimal h hx hv hy hb hk hs hr (by rw [add_comm];exact ho)⟩

theorem heavyOptimal (h : LocalData D F γ I) (hk : k ∈ I)
    (fr : Free D I (centered F r)) (fs : Free D I (centered F s))
    (hr : Through D F I r k) (hs : Through D F I s k) (hw : ∀ i ∈ I, 0 ≤ w i)
    (hw' : (∑ j ∈ I.erase k, w j) < w k) :
    ∃ x y, 0 ≤ realMat D *ᵥ x ∧ Over D I x w ∧ Corner D I x ∧
      y ∈ Lifts D I k ∧ Below D y x ∧ Optimal D I (centered F r) x ∧ Optimal D I (centered F s) x := by
  exact heavyOptimalWith h hk fr fs hr hs hw (fun _ hx _ _ ↦ heavyLift h hk hx) hw'

theorem heavyOptimalIntegral (h : LocalData D F γ I) (hk : k ∈ I)
    (fr : Free D I (centered F r)) (fs : Free D I (centered F s))
    (hr : Through D F I r k) (hs : Through D F I s k) (hw : ∀ i ∈ I, 0 ≤ w i)
    (hi : ∀ i ∈ I, ∃ m : ℤ, w i = m)
    (hw' : (∑ j ∈ I.erase k, w j) < w k) :
    ∃ x y, 0 ≤ realMat D *ᵥ x ∧ Over D I x w ∧ Corner D I x ∧
      y ∈ Lifts D I k ∧ Below D y x ∧ Optimal D I (centered F r) x ∧ Optimal D I (centered F s) x := by
  exact heavyOptimalWith h hk fr fs hr hs hw
    (fun _ hx he hv ↦ heavyLiftIntegral h hk hx he hv hi) hw'

end GroupOptimization.TrimodularIP.Caps
