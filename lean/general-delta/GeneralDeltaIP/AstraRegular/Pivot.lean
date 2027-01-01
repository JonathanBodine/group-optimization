import GeneralDeltaChallenges.AstraRegularPivot
import GroupOptimization.TU.SignedFactorization

namespace GroupOptimization.GeneralDeltaIP.Astra.Regular.Lower

open Matrix
open scoped Classical

variable {I J : Type}

/-- Integral Gauss pivot, following the certificate in SignedFactorization. -/
private theorem pivot_certificate [Fintype I] [DecidableEq I] (Q : Matrix I J ℤ) (k : I) (j : J)
    (hQ : Q.IsTotallyUnimodular) (hn : Q k j ≠ 0) :
    ∃ P : Matrix I I ℤ, IsUnit P ∧ pivoted Q k j = P * Q ∧
      (pivoted Q k j).IsTotallyUnimodular := by
  classical
  let B := (1 : Matrix I I ℤ).updateCol k (Q.col j)
  have hdet : B.det = Q k j := by
    change ((1 : Matrix I I ℤ).updateCol k (Q.col j)).det = _
    rw [← Matrix.cramer_apply,Matrix.cramer_one]
    rfl
  have hunit : IsUnit B.det := by
    rw [hdet]
    obtain ⟨s,hs⟩ := hQ.apply k j
    cases s <;> simp_all [← hs]
  have hs : Q k j * Q k j = 1 := by
    rcases Int.isUnit_iff.mp (hdet ▸ hunit : IsUnit (Q k j)) with h | h <;> simp [h]
  have hmul : B * pivoted Q k j = Q := by
    ext i l
    let D := pivoted Q k j
    change (∑ a, B i a * D a l) = _
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k)]
    have he : ∑ a ∈ Finset.univ.erase k, B i a * D a l =
        ∑ a ∈ Finset.univ.erase k, if a=i then D a l else 0 := by
      apply Finset.sum_congr rfl
      intro a ha
      simp [B,Matrix.updateCol_ne (Finset.ne_of_mem_erase ha),Matrix.one_apply,eq_comm]
    rw [he,Finset.sum_ite_eq']
    by_cases h : i=k
    · subst i
      simp [B,D,pivoted,← mul_assoc,hs]
    · simp [B,D,pivoted,h,sub_eq_add_neg]
      ring
  have heq : pivoted Q k j = B⁻¹ * Q := by
    exact (B.nonsing_inv_mul_cancel_left _ hunit).symm.trans (congrArg (B⁻¹ * ·) hmul)
  let source := (1 : Matrix I I ℤ).fromCols Q
  let pick : I ⊕ J → I ⊕ J := Sum.elim (fun i ↦ if i=k then .inr j else .inl i) Sum.inr
  have he : B.fromCols Q = source.submatrix id pick := by
    ext a (i | l)
    · by_cases h : i=k <;> simp [source,pick,B,fromCols,h]
    · rfl
  exact ⟨B⁻¹,(isUnit_iff_isUnit_det _).mpr (B.isUnit_nonsing_inv_det hunit),heq,

    heq ▸ Polyhedra.tu_basis_coordinates B Q (he ▸ hQ.one_fromCols.submatrix _ _) hunit⟩


variable {p q : ℕ} {X Y : Type}
    {D : Matrix (Fin p) X ℤ} {C : Matrix (Fin p) Y ℤ} {E : Matrix (Fin q) Y ℤ}

theorem exchange (tu : (fromBlocks D C 0 E).IsTotallyUnimodular)
    (i : Fin q) (j : Y) (nz : E i j ≠ 0) :
    ∃ C' E', step (fromBlocks D C 0 E) (fromBlocks D C' 0 E') ∧
      (fromBlocks D C' 0 E').IsTotallyUnimodular ∧
      (∀ a b, C' a b = C a b - C a j * E i j * E i b) ∧
      ∀ k, E k j = 0 → E' k = E k := by
  let R : Matrix (Fin p) Y ℤ := fun a b ↦ C a b - C a j * E i j * E i b
  obtain ⟨_,_,_,t⟩ := pivot_certificate (fromBlocks D C 0 E) (.inr i) (.inr j) tu nz
  have eq : fromBlocks D R 0 (pivoted E i j) = pivoted (fromBlocks D C 0 E) (.inr i) (.inr j) := by
    ext (a|a) (b|b) <;> simp [pivoted,R] <;> rfl
  refine ⟨R,pivoted E i j,⟨i,j,nz,eq⟩,eq.symm ▸ t,fun _ _ ↦ rfl,?_⟩
  intro k zero
  have ne : k ≠ i := by rintro rfl; contradiction
  funext b
  simp [pivoted,ne,zero]

end GroupOptimization.GeneralDeltaIP.Astra.Regular.Lower
