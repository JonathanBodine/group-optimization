import GeneralDeltaChallenges.PortNormalize
import GeneralDeltaIP.RankError.Chart

/-! # Lifting a regular binary chart with prescribed identity columns -/

namespace GroupOptimization.GeneralDeltaIP.PortChart

open Matrix

theorem lift_of_identity {E : Type} [Fintype E] {r : ℕ}
    (M : Matrix (Fin r) E Bin) (J : Fin r → E) (pivot : M.submatrix id J = 1)
    (reg : Binary.Regular (Submodule.span Bin (Set.range M.row))) :
    ∃ T : Matrix (Fin r) E ℤ, T.IsTotallyUnimodular ∧ T.map (Int.castRingHom Bin) = M := by
  let U := Submodule.span Bin (Set.range M.row)
  have mem (x : E → Bin) : x ∈ U ↔ ∃ c, c ᵥ* M = x := by
    simp only [U,Submodule.mem_span_range_iff_exists_fun,vecMul_eq_sum]
    rfl
  have read (c : Fin r → Bin) : (c ᵥ* M) ∘ J = c := by
    change c ᵥ* M.submatrix id J = c
    rw [pivot,vecMul_one]
  have bij : Function.Bijective (fun x : U ↦ x.val ∘ J) := by
    constructor
    · rintro ⟨x,hx⟩ ⟨y,hy⟩
      obtain ⟨c,rfl⟩ := (mem _).mp hx
      obtain ⟨d,rfl⟩ := (mem _).mp hy
      change (c ᵥ* M) ∘ J = (d ᵥ* M) ∘ J → _
      rw [read,read]
      rintro rfl
      rfl
    exact fun c ↦ ⟨⟨_,(mem _).mpr ⟨c,rfl⟩⟩,read c⟩
  obtain ⟨T,tu,eye,rows⟩ := RankError.regular_chart J reg bij
  refine ⟨T,tu,?_⟩
  have same (i) : (T.map (Int.castRingHom Bin)).row i = M.row i := by
    have left : (T.map (Int.castRingHom Bin)).row i ∈ U := by
      unfold U
      rw [← rows]
      exact Submodule.subset_span ⟨i,rfl⟩
    have right : M.row i ∈ U := Submodule.subset_span ⟨i,rfl⟩
    refine congrArg Subtype.val (bij.1 (a₁ := ⟨_,left⟩) (a₂ := ⟨_,right⟩) ?_)
    funext j
    change ((T.submatrix id J i j : ℤ) : Bin) = M.submatrix id J i j
    rw [eye,pivot]
    simp [Matrix.one_apply]
  exact Matrix.ext fun i j ↦ congrFun (same i) j

theorem lift : Lift := by
  rintro E _ r A ⟨⟨J,pivot,za,zb⟩,_⟩ reg
  let K : Fin (r+2) → E ⊕ Fin 3 :=
    Fin.cons (.inr 0) (Fin.cons (.inr 1) (fun i ↦ .inl (J i)))
  refine lift_of_identity A.extended K ?_ reg
  have entry (i j) : A.T i (J j) = if i = j then 1 else 0 := by
    simpa [Matrix.one_apply] using congrArg (fun M ↦ M i j) pivot
  ext i j
  refine Fin.cases ?_ (fun i ↦ Fin.cases ?_ (fun i ↦ ?_) i) i
  all_goals
    refine Fin.cases ?_ (fun j ↦ Fin.cases ?_ (fun j ↦ ?_) j) j
  all_goals simp [K,Table.extended,Table.mat,Matrix.one_apply,za]
  · exact (Fin.succ_ne_zero _).symm
  · exact (zb j).trans (ite_eq_right (fun h ↦
      Fin.succ_ne_zero j ((Fin.succ_injective _) h.symm))).symm
  · exact (ite_eq_right (fun h ↦ Fin.succ_ne_zero i ((Fin.succ_injective _) h))).symm
  exact entry _ _

end GroupOptimization.GeneralDeltaIP.PortChart
