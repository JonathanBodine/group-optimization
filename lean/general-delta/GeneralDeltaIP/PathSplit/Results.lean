import GeneralDeltaChallenges.PathShift
import GeneralDeltaIP.BinaryAlgebra.Results
import GeneralDeltaIP.Cost.Basic

/-! # Splitting a binary coordinate basis and reading the retained pivots -/

namespace GroupOptimization.GeneralDeltaIP.PathShift

open Finset Matrix Module BinaryCode

theorem split_ok : Split := by
  intro r n A S
  have sub (T : Finset (Fin r)) : space (rows A T) ≤ space A := by
    apply Submodule.span_mono
    rintro _ ⟨i,rfl⟩
    exact ⟨T.orderEmbOfFin rfl i,rfl⟩
  have member (T : Finset (Fin r)) (i : Fin r) (hi : i ∈ T) :
      A.row i ∈ space (rows A T) := by
    obtain ⟨j,rfl⟩ := (T.range_orderEmbOfFin rfl).ge hi
    exact Submodule.subset_span ⟨j,rfl⟩
  have eq : space A = space (rows A S) ⊔ space (rows A Sᶜ) := by
    refine le_antisymm (Submodule.span_le.mpr ?_) (sup_le (sub _) (sub _))
    rintro _ ⟨i,rfl⟩
    by_cases hi : i ∈ S
    · exact Submodule.mem_sup_left (member S i hi)
    exact Submodule.mem_sup_right (member Sᶜ i (mem_compl.mpr hi))
  refine ⟨eq,?_⟩
  rw [Binary.codimSum_comm,Binary.codimSum_of_le (sub S),eq]
  have sum := Submodule.finrank_sup_add_finrank_inf_eq (space (rows A S)) (space (rows A Sᶜ))
  have bound : finrank (ZMod 2) (space (rows A Sᶜ)) ≤ (Sᶜ).card := by
    rw [rank_space]
    simpa using rank_le_card_height (rows A Sᶜ)
  omega

theorem correct : Correct := by
  intro r n A S Y sub unit
  let f := order A ∘ (S.orderEmbOfFin rfl)
  obtain ⟨span,pivot,_⟩ := basisResult A
  have entry (i j) : basis A i (order A j) = if i = j then 1 else 0 := by
    change (basis A).submatrix id (order A) i j = _
    rw [pivot,Matrix.one_apply]
  have retained : (rows (basis A) S).submatrix id f = 1 := by
    ext i j
    simp [rows,f,entry,Matrix.one_apply]
  have omitted : (rows (basis A) Sᶜ).submatrix id f = 0 := by
    ext i j
    have ne : Sᶜ.orderEmbOfFin rfl i ≠ S.orderEmbOfFin rfl j := by
      intro eq
      exact mem_compl.mp (Sᶜ.orderEmbOfFin_mem rfl i) (eq.symm ▸ S.orderEmbOfFin_mem rfl j)
    simp [rows,f,entry,ne]
  rw [← span,(split_ok (basis A) S).1] at sub
  have perRow (i : Fin S.card) : ∃ d : Fin (Sᶜ).card → ZMod 2,
      Y.row i = (rows (basis A) S).row i + d ᵥ* rows (basis A) Sᶜ := by
    obtain ⟨x,hx,y,hy,eq⟩ := Submodule.mem_sup.mp (sub (Submodule.subset_span ⟨i,rfl⟩))
    obtain ⟨c,rfl⟩ := (mem_space_iff _ _).mp hx
    obtain ⟨d,rfl⟩ := (mem_space_iff _ _).mp hy
    have read : c ᵥ* (rows (basis A) S).submatrix id f +
        d ᵥ* (rows (basis A) Sᶜ).submatrix id f = (Y.submatrix id f).row i :=
      congrArg (fun w ↦ w ∘ f) eq
    rw [retained,omitted,vecMul_one,vecMul_zero,add_zero,unit] at read
    refine ⟨d,eq.symm.trans ?_⟩
    rw [read]
    change ((1 : Matrix (Fin S.card) (Fin S.card) (ZMod 2)) * rows (basis A) S).row i + _ = _
    rw [Matrix.one_mul]
  choose D hD using perRow
  exact ⟨Matrix.of D,Matrix.ext fun i j ↦ congrFun (hD i) j⟩

end GroupOptimization.GeneralDeltaIP.PathShift
