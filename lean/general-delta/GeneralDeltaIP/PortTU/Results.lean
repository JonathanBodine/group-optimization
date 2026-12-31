import GeneralDeltaChallenges.PortTU
import GeneralDeltaIP.Regularity.Lift
import GeneralDeltaIP.Saturation.Regular
import GeneralDeltaIP.Cap.Descent
import GroupOptimization.TU.Basic

/-! # Uniform circuit magnitudes and a single slack coordinate -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.PortSign

open Matrix Function Binary
open scoped Classical

variable {ι : Type} [Fintype ι] {r : ℕ}

/-- The section on the support is a line. A nonzero row of its TU
presentation gives a signed generator of this line. -/
private theorem uniform_of_cap {K : Submodule ℚ (ι → ℚ)} (cap : Cap.AtMost K 1) :
    uniform K := by
  intro x hx i j hi hj
  let S := support x
  have mem : restrictCoords ℚ S x ∈ sectionSpace K S := by
    refine mem_sectionSpace.mpr ⟨x,hx.1,?_,rfl⟩
    exact funext fun k ↦ not_not.mp k.property
  obtain ⟨m,B,_,pres,tu,_⟩ :=
    Saturation.exists_tu_presentation_of_atMost_one (cap.sectionSpace S)
  let R := (B.map (Int.castRingHom ℚ)).row
  have nonzero : ∃ u, R u ≠ 0 := by
    by_contra! h
    have vanishes : Cap.rowSpace B ≤ ⊥ := by
      apply Submodule.span_le.mpr
      rintro _ ⟨u,rfl⟩
      exact h u
    rw [← pres.2] at mem
    have zero : restrictCoords ℚ S x = 0 := vanishes mem
    exact hi (congrFun zero ⟨i,hi⟩)
  obtain ⟨u,hu⟩ := nonzero
  have row : R u ∈ sectionSpace K S := pres.2 ▸ Submodule.subset_span (Set.mem_range_self u)
  obtain ⟨y,hy,off,eq⟩ := mem_sectionSpace.mp row
  obtain ⟨c,rfl⟩ := hx.2.2 y hy fun k hk ↦ by
    by_contra miss
    exact hk (congrFun off ⟨k,miss⟩)
  have hc : c ≠ 0 := by
    rintro rfl
    exact hu (by simpa using eq.symm)
  have mag (k : S) : |c| * |x k| = 1 := by
    have e : c * x k = (B u k : ℚ) := congrFun eq k
    rw [← abs_mul,e]
    have ne := mul_ne_zero hc (show x k ≠ 0 from k.property)
    rw [e] at ne
    obtain ⟨s,hs⟩ := tu.apply u k
    rw [← hs] at ne ⊢
    cases s <;> norm_num
    norm_num at ne
  exact mul_left_cancel₀ (abs_ne_zero.mpr hc) ((mag ⟨i,hi⟩).trans (mag ⟨j,hj⟩).symm)

theorem uniformTU : UniformTU := by
  intro ι _ r T tu
  exact uniform_of_cap (Cap.atMost_dual_iff.mpr (tu_lift tu).1)

private def slack (T : Matrix (Fin r) ι ℤ) (a : ι → ℤ) :
    Matrix (Fin (r+1)) (ι ⊕ Unit) ℤ :=
  ((append T a).fromCols 1).submatrix id (Sum.map id fun _ ↦ (0 : Fin (r+1)))

private theorem mem_slack (T : Matrix (Fin r) ι ℤ) (a : ι → ℤ) (z : ι ⊕ Unit → ℚ) :
    z ∈ dual (Cap.rowSpace (slack T a)) ↔
      z ∘ Sum.inl ∈ dual (Cap.rowSpace T) ∧ z (.inr ()) = -observe a (z ∘ Sum.inl) := by
  simp only [Cap.dual_rowSpace,LinearMap.mem_ker,mulVecLin_apply]
  have first : ((slack T a).map (Int.castRingHom ℚ) *ᵥ z) 0 =
      observe a (z ∘ Sum.inl) + z (.inr ()) := by
    simp [mulVec,dotProduct,Fintype.sum_sum_type,slack,append,observe]
    rfl
  have other (i : Fin r) : ((slack T a).map (Int.castRingHom ℚ) *ᵥ z) i.succ =
      (T.map (Int.castRingHom ℚ) *ᵥ (z ∘ Sum.inl)) i := by
    simp [mulVec,dotProduct,Fintype.sum_sum_type,slack,append]
    rfl
  constructor
  · intro h
    rw [h,Pi.zero_apply] at first
    exact ⟨funext fun i ↦ (other i).symm.trans (congrFun h _),by linarith⟩
  rintro ⟨h,eq⟩
  funext i
  cases i using Fin.cases with
  | zero => rw [first,eq,add_neg_cancel,Pi.zero_apply]
  | succ i => rw [other,h,Pi.zero_apply,Pi.zero_apply]

/-- The slack is uniquely determined by the old coordinates, so lifting
an atom through the new equation preserves support minimality. -/
theorem channelTU : ChannelTU := by
  intro ι _ r T a tu x hx i hi
  by_cases hz : observe a x = 0
  · exact .inl hz
  let z : ι ⊕ Unit → ℚ := Sum.elim x fun _ ↦ -observe a x
  have lifted : atom (dual (Cap.rowSpace (slack T a))) z := by
    refine ⟨(mem_slack T a z).mpr ⟨hx.1,rfl⟩,fun h ↦ hi (congrFun h (.inl i)),?_⟩
    intro w hw sub
    obtain ⟨mem,eq⟩ := (mem_slack T a w).mp hw
    obtain ⟨c,hc⟩ := hx.2.2 _ mem fun k hk ↦ sub (show Sum.inl k ∈ support w from hk)
    refine ⟨c,?_⟩
    funext k
    match k with
    | .inl j => exact congrFun hc j
    | .inr () =>
      rw [eq,hc,map_smul,← smul_neg]
      rfl
  have h : (slack T a).IsTotallyUnimodular := tu.fromCols_one.submatrix _ _
  have e := uniformTU _ h z lifted (.inr ()) (.inl i) (neg_ne_zero.mpr hz) hi
  exact .inr ((abs_neg _).symm.trans e)

end GroupOptimization.GeneralDeltaIP.PortSign
