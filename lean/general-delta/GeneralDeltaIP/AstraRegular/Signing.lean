import GeneralDeltaChallenges.AstraRegularSigning
import GroupOptimization.TU.Basic
import GeneralDeltaIP.AstraRegular.Adapt
import GeneralDeltaIP.Glue.Signing
import GeneralDeltaIP.Saturation.RankLoss

/-! # Signed lifts via the parity form of Ghouila–Houri -/

set_option autoImplicit false
noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Astra.Regular

open Matrix Function Binary Relations Triangular Module Polyhedra Verifier Saturation
open scoped Classical

variable {E : Type} [Fintype E] {r : ℕ} {T : Matrix (Fin r) E ℤ}
  {V : Space E} {U : Submodule ℚ (E → ℚ)}

namespace Signing

theorem forward (tu : T.IsTotallyUnimodular) :
    SignedLift (rowSpace T) (Cap.rowSpace T) := by
  obtain ⟨_,red⟩ := tu_lift tu
  refine ⟨by rw [← red,finrank_modTwo],?_⟩
  intro x hx
  obtain ⟨t,rfl⟩ := mem_rowSpace_iff.mp hx
  obtain ⟨u,matchU,small⟩ := (Glue.tu_iff_rows T).mp tu (digits t)
  have castU : Int.castRingHom (ZMod 2) ∘ u = t := by
    funext i
    exact ((ZMod.intCast_eq_intCast_iff' _ _ 2).mpr (matchU i).2).trans (cast_digits _ _)
  refine ⟨u ᵥ* T,fun j ↦ ?_,?_,?_⟩
  · simpa [Glue.activity,vecMul,dotProduct,mul_comm] using small j
  · rw [Cap.rowSpace_eq_range]
    exact ⟨Int.castRingHom ℚ ∘ u,by
      rw [mulVecLin_apply,mulVec_transpose]
      exact funext fun j ↦ (RingHom.map_vecMul _ _ _ j).symm⟩
  exact funext fun j ↦ (RingHom.map_vecMul (Int.castRingHom (ZMod 2)) T u j).trans
    (by rw [castU]; rfl)

omit [Fintype E] in
theorem span_chart {K : Type} [Field K] [Finite E] (A : Matrix (Fin r) E K)
    (B : Submodule K (E → K)) (dim : finrank K B = r)
    (f : Fin r → E) (unit : A.submatrix id f = 1) (mem : ∀ i, A.row i ∈ B) :
    Submodule.span K (Set.range A.row) = B := by
  have indep : LinearIndependent K A.row := by
    apply Fintype.linearIndependent_iff.mpr
    intro x hx
    have eq : x ᵥ* A = 0 := by rw [vecMul_eq_sum]; exact hx
    have h : x ᵥ* A.submatrix id f = 0 := funext fun i ↦ congrFun eq (f i)
    rw [unit,vecMul_one] at h
    exact fun i ↦ congrFun h i
  apply Submodule.eq_of_le_of_finrank_eq
  · exact Submodule.span_le.mpr (Set.range_subset_iff.mpr mem)
  rw [finrank_span_eq_card indep,Fintype.card_fin,dim]

theorem rows (signed : SignedLift V U) :
    ∃ (n : ℕ) (A : Matrix (Fin n) E ℤ) (f : Fin n → E),
      A.submatrix id f = 1 ∧ rowSpace A = V ∧ Cap.rowSpace A = U := by
  obtain ⟨B,_,chart,dim⟩ := PairRepair.chartOn V _ (Pack.detect V)
  let e := (Fintype.equivFin B).symm
  let f := fun i ↦ (e i).val
  have lift (i) : ∃ y : E → ℤ, (fun j ↦ (y j : ℚ)) ∈ U ∧
      (fun j ↦ (y j : ZMod 2)) ∈ V ∧ ∀ j, y (f j) = if i = j then 1 else 0 := by
    obtain ⟨x,hx,unit⟩ := (PairRepair.onUnits _ _).mp chart.2 _ (e i).property
    obtain ⟨y,small,mem,red⟩ := signed.2 _ hx
    have sign : y (f i) = 1 ∨ y (f i) = -1 := by
      have h : (y (f i) : ZMod 2) = 1 := (congrFun red _).trans
        ((unit _ (e i).property).trans (ite_eq_left rfl))
      rcases small (f i) with a|a|a
      · simp [a] at h
      · exact Or.inl a
      exact Or.inr a
    refine ⟨y (f i) • y,?_,?_,?_⟩
    · simp
      exact U.smul_mem (y (f i) : ℚ) mem
    · simp
      exact V.smul_mem (y (f i) : ZMod 2) (red.symm ▸ hx)
    intro j
    by_cases h : i = j
    · subst j
      rcases sign with s|s <;> simp [s]
    have ne : f j ≠ f i := fun eq ↦ h (e.injective (Subtype.ext eq.symm))
    have z : (y (f j) : ZMod 2) = 0 := (congrFun red _).trans
      ((unit _ (e j).property).trans (ite_eq_right ne))
    rcases small (f j) with a|a|a <;> simp [a,h] at z ⊢
  choose A q v a using lift
  have units : (Matrix.of A).submatrix id f = 1 := by ext i j; simp [a,Matrix.one_apply]
  rw [← Nat.card_coe_set_eq,Nat.card_eq_fintype_card] at dim
  refine ⟨_,Matrix.of A,f,units,?_,?_⟩
  · apply span_chart ((Matrix.of A).map (Int.castRingHom (ZMod 2))) _ dim.symm f _ v
    ext i j
    simp [a,Matrix.one_apply]
  apply span_chart ((Matrix.of A).map (Int.castRingHom ℚ)) _ (signed.1.trans dim.symm) f _ q
  ext i j
  simp [a,Matrix.one_apply]

theorem reverse (signed : SignedLift V U) : Regular V := by
  obtain ⟨n,A,f,unit,red,rat⟩ := rows signed
  refine ⟨n,A,(Glue.tu_iff_rows A).mpr ?_,red⟩
  intro x
  let t := Int.castRingHom (ZMod 2) ∘ x
  have base : cocycle A t ∈ V := red ▸ cocycle_mem _ _
  obtain ⟨y,small,mem,eq⟩ := signed.2 _ base
  have fy (i) : (y (f i) : ZMod 2) = (x i : ZMod 2) := by
    rw [show (y (f i) : ZMod 2) = _ from congrFun eq (f i)]
    have one : (A.submatrix id f).map (Int.castRingHom (ZMod 2)) = 1 := by
      rw [unit]; ext j k; simp [Matrix.one_apply]
    exact congrFun (show t ᵥ* (A.submatrix id f).map (Int.castRingHom (ZMod 2)) = t by
      rw [one,vecMul_one]) i
  refine ⟨y ∘ f,fun i ↦ ⟨small _,(ZMod.intCast_eq_intCast_iff' _ _ 2).mp (fy i)⟩,?_⟩
  rw [← rat,Cap.rowSpace_eq_range] at mem
  obtain ⟨v,hv⟩ := mem
  rw [mulVecLin_apply,mulVec_transpose] at hv
  have vv : v = fun i ↦ (y (f i) : ℚ) := by
    have one : (A.submatrix id f).map (Int.castRingHom ℚ) = 1 := by
      rw [unit]; ext j k; simp [Matrix.one_apply]
    rw [← vecMul_one v,← one]
    exact funext fun i ↦ congrFun hv (f i)
  intro j
  have e : Glue.activity A (y ∘ f) j = y j := by
    apply Int.cast_injective (α := ℚ)
    rw [vv] at hv
    simpa [vecMul,dotProduct,Glue.activity,mul_comm] using congrFun hv j
  rw [e]
  exact small j

end Signing

theorem signedCriterion : SignedCriterion := by
  intro E _ V
  refine ⟨⟨?_,fun ⟨_,s⟩ ↦ Signing.reverse s⟩,?_⟩
  · rintro ⟨r,T,tu,rfl⟩
    exact ⟨_,Signing.forward tu⟩
  rintro r T tu rfl
  refine ⟨Signing.forward tu,fun X _ ↦ ?_⟩
  obtain ⟨cap,red⟩ := tu_lift tu
  rw [← red,project_modTwo_of_atMost_one cap,finrank_modTwo]

end GroupOptimization.GeneralDeltaIP.Astra.Regular
