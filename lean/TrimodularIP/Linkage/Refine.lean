import TrimodularIP.Linkage.Dominant

/-! # Generic refinements preserving prescribed minimizing lifts -/

set_option autoImplicit false
noncomputable section

namespace GroupOptimization.TrimodularIP.Linkage

open Circuits Representatives Sites Sites.Projection Matrix Finset Function
open scoped Classical

variable {ι κ τ : Type} [Fintype ι] {n : ℕ} {D : Matrix ι (Fin n) ℤ}
  {F : Matrix κ (Fin n) ℝ} {γ r : Fin n → ℤ} {I J S T : Finset ι}
  {x y z d : Fin n → ℝ} {i j a b : ι} {P c : Form n}

open Filter Topology

def Best (D : Matrix ι (Fin n) ℤ) (I : Finset ι) (P : Form n) (i : ι)
    (x : Fin n → ℝ) : Prop := x ∈ Lifts D I i ∧ Lower D I P i (P x)

theorem Best.mem (h : LocalData D F γ I) (hb : Best D I P i x) :
    x ∈ fiber D I {i} := by
  obtain ⟨r,hr,rfl⟩ := hb.1
  exact lift_mem h hr

theorem best_exists (h : LocalData D F γ I) (hf : Free D I P) (hi : i ∈ I) :
    ∃ x, Best D I P i x := by
  obtain ⟨a,ha,r,hr,rfl⟩ := minimum h hi hf
  exact ⟨_,⟨r,hr,rfl⟩,ha⟩

theorem Generic.change (hg : Generic D c) (P : Form n) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, Generic D (P + t • c) := by
  apply eventually_all.mpr
  intro Z
  by_cases he : ∀ y, Fixed D Z y → c y = 0
  · exact Eventually.of_forall (fun _ _ ↦ hg Z he)
  push Not at he
  obtain ⟨v,hv,hn⟩ := he
  exact (avoid_change v (.inr hn : P v ≠ 0 ∨ c v ≠ 0)).mono fun _ h hc ↦
    (h (hc _ hv)).elim

theorem small_refine (h : LocalData D F γ I) (hf : Free D I P) (c : Form n) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ i ∈ I, ∀ x, Best D I (P + t • c) i x → Best D I P i x := by
  apply eventually_all.mpr
  intro i
  by_cases hi : i ∈ I
  · obtain ⟨z,hz⟩ := best_exists h hf hi
    let A := {r | IsLift D I i r}
    let this : Fintype A := (finite_lifts h i).fintype
    have hav (r : A) : ∀ᶠ t : ℝ in 𝓝[>] 0, Best D I (P + t • c) i (realVec r.val) →
        Best D I P i (realVec r.val) := by
      rcases le_or_gt (P (realVec r.val)) (P z) with he|he
      · exact Eventually.of_forall fun _ hb ↦ ⟨hb.1,fun y hy ↦ he.trans (hz.2 y hy)⟩
      have hh := small_change (realVec r.val - z) P c
        (Ioi_mem_nhds (show 0 < P (realVec r.val - z) by rw [map_sub]; linarith))
      apply hh.mono
      intro t ht hb
      have hh' := hb.2 z (hz.mem h)
      change 0 < (P + t • c) (realVec r.val - z) at ht
      rw [map_sub] at ht
      exact (not_lt_of_ge hh' (sub_pos.mp ht)).elim
    filter_upwards [eventually_all.mpr hav] with t ht _ x hx
    obtain ⟨r,hr,rfl⟩ := hx.1
    exact ht ⟨r,hr⟩ hx
  simp [hi]

theorem exposeLift (h : LocalData D F γ I) (hi : i ∈ I) (hx : x ∈ Lifts D I i) :
    ∃ c, Generic D c ∧ Increasing D c ∧ ∀ y ∈ Lifts D I i, c x ≤ c y := by
  let A := univ.filter fun i ↦ position D i x = 0
  let P := ∑ i ∈ A, position D i
  have hp : P x < 1 := by
    unfold P
    rw [LinearMap.sum_apply,sum_eq_zero (fun j hj ↦ (mem_filter.mp hj).2)]
    norm_num
  obtain ⟨c,hc,hx',hg⟩ := makeGeneric h.rows P x hp
  refine ⟨c,hg,fun z hz ↦ le_trans ?_ (hc z hz),?_⟩
  · unfold P
    rw [LinearMap.sum_apply]
    exact Finset.sum_nonneg fun i _ ↦ hz i
  rintro _ ⟨r,hr,rfl⟩
  by_cases he : Below D (realVec r) x
  · have eq := (pivot_lift h hi hx).eq he
    rw [(pivot_lift h hi (x := realVec r) ⟨r,hr,rfl⟩).1,one_smul] at eq
    exact (congrArg c eq.symm).le
  unfold Below at he
  push Not at he
  obtain ⟨j,hj,hj'⟩ := he
  apply le_trans _ (hc _ hr.1.nonneg)
  unfold P
  rw [LinearMap.sum_apply]
  have hb := (position_bit h.rows hr.1 j).resolve_left hj'
  exact (hx'.le.trans hb.ge).trans (single_le_sum (f := fun i ↦ position D i (realVec r))
    (fun k _ ↦ hr.1.nonneg k) (mem_filter.mpr ⟨mem_univ _,hj⟩))

theorem refineLift (h : LocalData D F γ I) (hf : Free D I P)
    (hi : i ∈ I) (hx : Best D I P i x) :
    ∃ c, Generic D c ∧ Free D I c ∧ Best D I c i x ∧
      ∀ j ∈ I, ∀ y, Best D I c j y → Best D I P j y := by
  obtain ⟨c,hg,hc,he⟩ := exposeLift h hi hx.1
  obtain ⟨t,⟨ht,ht'⟩,hp⟩ := (((hg.change P).and (small_refine h hf c)).and
    self_mem_nhdsWithin).exists
  have hp' : 0 ≤ t := (show 0 < t from hp).le
  have hfree : Free D I (P + t • c) := fun z hz ↦
    add_nonneg (hf z hz) (mul_nonneg hp' (hc z hz.1))
  refine ⟨_,ht,hfree,⟨hx.1,(lift_lower h hi hfree).mpr fun r hr ↦ ?_⟩,ht'⟩
  exact add_le_add (hx.2 _ (lift_mem h hr))
    (mul_le_mul_of_nonneg_left (he _ ⟨r,hr,rfl⟩) hp')

end GroupOptimization.TrimodularIP.Linkage
