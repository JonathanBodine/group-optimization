import GeneralDeltaChallenges.PortExport
import GroupOptimization.TU.Basic
import GroupOptimization.Circuits.Rational

/-! # Private blocks, their kernels and the support of each circuit -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.PortMinor

open Matrix Function Finset Circuits
open scoped Classical

private theorem partTU {E : Type} [Fintype E] {p t : ℕ} {P : Part E p t}
    (h : P.Good) : P.T.IsTotallyUnimodular := by
  have given := h.1
  generalize P.a = a, P.b = b, P.u = u, P.v = v at given
  cases given with
  | none tu _ => exact tu
  | edge a u tu _ => exact tu.submatrix Fin.succ id
  | pair a b u v tu _ => exact tu.submatrix (fun i : Fin p ↦ i.succ.succ) Sum.inl

variable {I Y : Type} {E : I → Type} {p : I → ℕ} {t : ℕ}

/-- Activate the blocks one at a time, leaving all labels in place. -/
private def masked (P : Parts E p t) (Y : Type) (s : Finset I) :
    Matrix (Rows p) (Labels E Y) ℤ :=
  Matrix.of fun r j ↦ if r.1 ∈ s then privateMat P Y r j else 0

private theorem masked_tu (P : Parts E p t) (Y : Type)
    (tu : ∀ i, (P i).T.IsTotallyUnimodular) (s : Finset I) :
    (masked P Y s).IsTotallyUnimodular := by
  induction s using Finset.induction_on with
  | empty =>
    rw [isTotallyUnimodular_iff]
    intro k f g
    cases k with
    | zero => exact ⟨1,by simp⟩
    | succ k =>
      exact ⟨0,(det_eq_zero_of_row_eq_zero 0 (by simp [masked])).symm⟩
  | @insert i s _ ih =>
    let f : Rows p → Fin (p i) ⊕ Rows p := fun r ↦
      if h : r.1 = i then .inl (h ▸ r.2) else .inr r
    let g : Labels E Y → E i ⊕ Labels E Y := Sum.elim
      (fun j ↦ if h : j.1 = i then .inl (h ▸ j.2) else .inr (.inl j))
      (fun y ↦ .inr (.inr y))
    have eq : masked P Y (insert i s) =
        (fromBlocks (P i).T 0 0 (masked P Y s)).submatrix f g := by
      ext ⟨k,r⟩ (⟨l,j⟩ | y)
      · by_cases hk : k = i <;> by_cases hl : l = i
        · subst k l
          simp [masked,privateMat,f,g]
        · subst k
          simp [masked,privateMat,f,g,hl,Ne.symm hl]
        · subst l
          simp [masked,privateMat,f,g,hk]
        · simp [masked,privateMat,f,g,hk,hl]
      by_cases hk : k = i <;> simp [masked,privateMat,f,g,hk]
    rw [eq]
    exact (Polyhedra.tu_block_diagonal (tu i) ih).submatrix _ _

theorem integralTU : IntegralTU := by
  intro I Y _ _ _ E _ p t P good
  have eq : privateMat P Y = masked P Y univ := by
    ext i j
    simp [masked]
  rw [eq]
  exact masked_tu P Y (fun i ↦ partTU (good i)) _

theorem across : Across := by
  intro I Y _ _ _ E _ p t P z
  have row (i : I) (r : Fin (p i)) : (privateMat P Y *ᵥ z) ⟨i,r⟩ =
      ((P i).T *ᵥ (fun j ↦ z (.inl ⟨i,j⟩))) r := by
    rw [privateMat,fromCols_mulVec,zero_mulVec,add_zero]
    simp only [mulVec,dotProduct,Fintype.sum_sigma,Matrix.of_apply]
    rw [sum_eq_single i]
    · simp
    · intro k _ ne
      simp [Ne.symm ne]
    simp
  constructor
  · exact fun h i ↦ funext fun r ↦ (row i r).symm.trans (congrFun h _)
  intro h
  funext ⟨i,r⟩
  exact (row i r).trans (congrFun (h i) r)

theorem isolated : Isolated := by
  intro I Y _ _ _ E _ p t P z circ
  obtain ⟨j,hj⟩ := Function.ne_iff.mp (realVec_eq_zero.not.mp circ.elementary.ne)
  let w := fun k ↦ if own k = own j then z k else 0
  have nz : w ≠ 0 := fun h ↦ hj (by simpa [w] using congrFun h j)
  have each := (across P z).mp (mem_null.mp circ.elementary.mem)
  have ker : privateMat P Y *ᵥ w = 0 := by
    apply (across P w).mpr
    intro i
    by_cases h : Sum.inl i = own j
    · simpa [w,show ∀ k : E i, own (Y := Y) (Sum.inl ⟨i,k⟩) = own j from fun _ ↦ h]
        using each i
    have zero : (fun k : E i ↦ w (.inl ⟨i,k⟩)) = 0 :=
      funext fun _ ↦ ite_eq_right h
    rw [zero,mulVec_zero]
  have sub : support (realVec w) ⊆ support (realVec z) := by
    rw [support_realVec,support_realVec]
    intro k hk e
    exact hk (by simp [w,e])
  have same := circ.elementary.minimal _ (mem_null.mpr ker) (realVec_eq_zero.not.mpr nz) sub
  rw [support_realVec,support_realVec] at same
  refine ⟨own j,fun k hk ↦ ?_⟩
  by_contra miss
  exact (show w k ≠ 0 from same.symm.subset hk) (ite_eq_right miss)

end GroupOptimization.GeneralDeltaIP.PortMinor
