import GeneralDeltaChallenges.PortMatch
import GeneralDeltaIP.Splitting.Coordinates
import GroupOptimization.TU.Basic

/-! # Matching rational lifts at cap one on a common binary basis -/

namespace GroupOptimization.GeneralDeltaIP.PortSign

open Matrix Module Saturation Cap Splitting
open scoped Classical

variable {ι : Type} [Fintype ι] {r : ℕ} {K L : Submodule ℚ (ι → ℚ)}
    {A B : Matrix (Fin r) ι ℤ} {J : Fin r → ι}

private theorem secondChart (cap : AtMost L 1) (dim : finrank ℚ L = r)
    (onto : Function.Surjective (fun x : modTwo L ↦ fun i ↦ x.val (J i))) :
    ∃ B : Matrix (Fin r) ι ℤ, B.IsTotallyUnimodular ∧ B.submatrix id J = 1 ∧
      ∀ i, (fun j ↦ (B i j : ℚ)) ∈ L := by
  have top : (modTwo L).map (LinearMap.funLeft (ZMod 2) (ZMod 2) J) = ⊤ := by
    apply top_unique
    intro y _
    obtain ⟨x,hx⟩ := onto y
    exact ⟨x.val,x.property,hx⟩
  have ex := exists_presentation L
  rw [dim] at ex
  obtain ⟨P,hP⟩ := ex
  have odd := (odd_normalized_iff_binary_basis hP J).mpr top
  have nz := (normalized_ne_zero_iff P J).mp (fun h ↦ odd (h.symm ▸ dvd_zero _))
  obtain ⟨M,tu,piv,rows⟩ := exists_rational_tu_chart hP cap nz
  obtain ⟨B,hB,rfl⟩ := integral_of_rational_tu tu
  refine ⟨B,hB,?_,rows⟩
  ext i j
  apply Int.cast_injective (α := ℚ)
  simpa [Matrix.one_apply] using congrArg (fun N ↦ N i j) piv

omit [Fintype ι] in
private theorem zero_iff (tu : A.IsTotallyUnimodular) (i : Fin r) (j : ι) :
    A i j = 0 ↔ (A i j : ZMod 2) = 0 := by
  obtain ⟨s,hs⟩ := tu.apply i j
  rw [← hs]
  cases s <;> decide

omit [Fintype ι] in
private theorem pattern (pres : Presents A K) (tu : A.IsTotallyUnimodular)
    (piv : A.submatrix id J = 1) (good : B.IsTotallyUnimodular)
    (piv' : B.submatrix id J = 1) (rows : ∀ i, (fun j ↦ (B i j : ℚ)) ∈ L)
    (same : modTwo K = modTwo L)
    (inj : Function.Injective (fun x : modTwo K ↦ fun i ↦ x.val (J i))) :
    ∀ i j, A i j = 0 ↔ B i j = 0 := by
  intro i j
  have ax : (fun k ↦ (A i k : ZMod 2)) ∈ modTwo K := by
    refine mem_modTwo.mpr ⟨A i,?_,rfl⟩
    rw [← pres.2]
    exact Submodule.subset_span ⟨i,rfl⟩
  have bx : (fun k ↦ (B i k : ZMod 2)) ∈ modTwo K := by
    rw [same]
    exact mem_modTwo.mpr ⟨B i,rows i,rfl⟩
  have eq := inj (a₁ := ⟨_,ax⟩) (a₂ := ⟨_,bx⟩) (funext fun k ↦
    congrArg (Int.cast : ℤ → ZMod 2) (congrArg (fun M ↦ M i k) (piv.trans piv'.symm)))
  rw [zero_iff tu,zero_iff good]
  exact iff_of_eq (congrArg (fun x : modTwo K ↦ x.val j = 0) eq)

private theorem transfer (pres : Presents A K) (rows : ∀ i, (fun j ↦ (B i j : ℚ)) ∈ L)
    (dim : finrank ℚ L = r) (s : Fin r → ℤˣ) (t : ι → ℤˣ)
    (sign : ∀ i j, B i j = (s i : ℤ) * A i j * (t j : ℤ)) :
    ∃ X, Matches X K L := by
  let X := {j | (t j : ℤ) = -1}
  let f : (ι → ℚ) →ₗ[ℚ] (ι → ℚ) :=
    { toFun := flip X
      map_add' := by
        intro x y
        funext j
        by_cases hj : j ∈ X <;> simp [flip,hj,add_comm]
      map_smul' := by
        intro c x
        funext j
        by_cases hj : j ∈ X <;> simp [flip,hj] }
  have inj : Function.Injective f := by
    intro x y eq
    funext j
    have h : flip X x j = flip X y j := congrFun eq j
    by_cases hj : j ∈ X <;> simpa [flip,hj] using h
  have image : K.map f = L := by
    apply Submodule.eq_of_le_of_finrank_eq
    · rw [← pres.2,Cap.rowSpace,Submodule.map_span,← Set.range_comp]
      apply Submodule.span_le.mpr
      rintro _ ⟨i,rfl⟩
      apply (L.smul_mem_iff (Int.cast_ne_zero.mpr (s i).ne_zero : ((s i : ℤ) : ℚ) ≠ 0)).mp
      suffices ((s i : ℤ) : ℚ) • flip X (fun j ↦ (A i j : ℚ)) =
          (fun j ↦ (B i j : ℚ)) by
        exact this.symm ▸ rows i
      funext j
      rcases Int.isUnit_iff.mp (t j).isUnit with h|h
      · have hj : j ∉ X := by change ¬ (t j : ℤ) = -1; rw [h]; decide
        simp [sign,flip,hj,h]
      · have hj : j ∈ X := h
        simp [sign,flip,hj,h]
    rw [← (Submodule.equivMapOfInjective _ inj K).finrank_eq,pres.dim,dim]
  refine ⟨X,fun x ↦ ?_⟩
  rw [← image]
  exact ⟨fun hx ↦ ⟨x,hx,rfl⟩,fun ⟨y,hy,e⟩ ↦ (inj (show f y = f x from e)) ▸ hy⟩

theorem singleMatch : SingleMatch := by
  intro ι _ K L one two same
  have cap := rho_le_iff.mp one.le
  obtain ⟨r,A,J,pres,tu,piv⟩ := exists_tu_presentation_of_atMost_one cap
  have basis : CoordinateBasis K J := ⟨A,pres,by simp [magnitude,piv]⟩
  have bij := (basis.bijective cap).2
  have dim : finrank ℚ L = r := by
    rw [← finrank_modTwo,← same,finrank_modTwo,pres.dim]
  have onto := bij.2
  rw [same] at onto
  obtain ⟨B,good,piv',rows⟩ := secondChart (rho_le_iff.mp two.le) dim onto
  have zeros := pattern pres tu piv good piv' rows same bij.1
  let e := Fintype.equivFin ι
  obtain ⟨s,t,sign⟩ := Polyhedra.uniqueSigning _ _ _ _
    (tu.submatrix id e.symm) (good.submatrix id e.symm) (fun i j ↦ zeros i (e.symm j))
  refine transfer pres rows dim s (t ∘ e) ?_
  intro i j
  simpa using sign i (e j)

end GroupOptimization.GeneralDeltaIP.PortSign
