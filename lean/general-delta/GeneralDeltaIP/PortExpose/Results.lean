import GeneralDeltaChallenges.PortMultiple
import GeneralDeltaIP.PortIntegral.Results
import GeneralDeltaIP.PortCollapse.Results
import GeneralDeltaIP.PortSubstitute.Reduce

/-! # Exposing one private part while retaining all other private rows -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.PortMinor

open Matrix Schur

private def splitAtIndex {I : Type} (i : I) (E : I → Type) :
    E i ⊕ (Σ j : {j // j ≠ i}, E j) ≃ (Σ j, E j) := by
  classical
  exact {
    toFun := Sum.elim (Sigma.mk i) (fun j ↦ ⟨j.1.1,j.2⟩)
    invFun := fun j ↦ if h : j.1 = i then .inl (h ▸ j.2) else .inr ⟨⟨j.1,h⟩,j.2⟩
    left_inv := by
      rintro (x|⟨⟨j,h⟩,x⟩)
      · simp
      simp [h]
    right_inv := by
      rintro ⟨j,x⟩
      by_cases h : j = i
      · subst j
        simp
      simp [h] }

private def swapParts (A B C : Type) : A ⊕ (B ⊕ C) ≃ B ⊕ (A ⊕ C) :=
  (Equiv.sumAssoc A B C).symm.trans
    (((Equiv.sumComm A B).sumCongr (Equiv.refl C)).trans (Equiv.sumAssoc B A C))

variable {I Y : Type} {E : I → Type} {p : I → ℕ} {t : ℕ}

private theorem tail_entry (i : I) (P : Parts E p t)
    (r : Rows (fun j : {j // j ≠ i} ↦ p j))
    (c : Σ j : {j // j ≠ i}, E j) :
    privateRows P ⟨r.1.1,r.2⟩ ⟨c.1.1,c.2⟩ = privateRows (tail i P) r c := by
  obtain ⟨j,x⟩ := r
  obtain ⟨k,y⟩ := c
  by_cases h : j = k
  · subst k
    simp [privateRows,tail]
  simp [privateRows,h,show j.val ≠ k.val from fun e ↦ h (Subtype.ext e)]

theorem expose : Expose := by
  intro I Y _ _ E _ p t i P C good
  let R := Rows (fun j : {j // j ≠ i} ↦ p j)
  let X := Σ j : {j // j ≠ i}, E j
  let q := Fintype.card R
  let d : Fin q ≃ R := (Fintype.equivFin R).symm
  let e := (Equiv.refl (Fin t)).sumCongr d
  let r : Fin (p i) ⊕ (Fin t ⊕ Fin q) ≃ Fin t ⊕ Rows p :=
    (swapParts _ _ _).trans ((Equiv.refl _).sumCongr
      (((Equiv.refl _).sumCongr d).trans (splitAtIndex i (fun j ↦ Fin (p j)))))
  let f : E i ⊕ (X ⊕ Y) ≃ (Σ j, E j) ⊕ Y :=
    (Equiv.sumAssoc _ _ _).symm.trans ((splitAtIndex i E).sumCongr (Equiv.refl Y))
  let D := (expanded (tail i P) C).submatrix e id
  have left : (expanded P C).submatrix r f =
      block (rat (P i).T) (inject (P i).a (P i).b (P i).u (P i).v) D := by
    ext (a|a|a) (b|b|b)
    · change privateRows P ⟨i,a⟩ ⟨i,b⟩ = _
      simp [privateRows,block,rat]
    · change privateRows P ⟨i,a⟩ ⟨b.1.1,b.2⟩ = 0
      simp [privateRows,b.1.2.symm]
    · rfl
    · rfl
    · rfl
    · rfl
    · change privateRows P ⟨(d a).1.1,(d a).2⟩ ⟨i,b⟩ = 0
      simp [privateRows,(d a).1.2]
    · exact tail_entry i P (d a) b
    rfl
  have right : (expanded (tail i P) (attached i P C)).submatrix e (swapParts (Fin 3) X Y) =
      (namedMatrix (padded t q (P i).u) (padded t q (P i).v)).fromCols D := by
    ext (a|a) (b|b|b)
    · fin_cases b <;> rfl
    · rfl
    · rfl
    · fin_cases b <;> simp [expanded,swapParts,namedMatrix,trio,padded,e]
    · rfl
    rfl
  rw [← permute (expanded P C) r f,left,collapse (integral good.1 good.2) D,← right,permute]

end GroupOptimization.GeneralDeltaIP.PortMinor
