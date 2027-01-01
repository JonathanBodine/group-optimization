import GeneralDeltaIP.AstraHost.Confine

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Astra.Host

open Matrix Module GroupSFM GroupSFM.Machine GroupConstrainedIP
open Polyhedra IP GroupConstrainedIP.Certificates TrimodularIP.Margin TrimodularIP.Program
open scoped Classical

/-! # Attaching an arbitrary TU family of auxiliary columns -/

variable {n p d q : ℕ} {J : Type} {M : Mat ℤ p n} {P : Mat ℤ d n}
    {I : Fin p → Fin n} {U : Matrix (Fin d) J ℤ}

theorem det_from_directions (tu : U.IsTotallyUnimodular) (A : Mat ℤ d d)
    (h : ∀ j, RepresentsDir U (A.col j)) : |A.det| ≤ 1 := by
  by_cases z : ∃ j, A.col j = 0
  · obtain ⟨j,e⟩ := z
    rw [det_eq_zero_of_column_eq_zero j (fun i ↦ congrFun e i)]
    simp
  push Not at z
  have ex (j) : ∃ l : J, ∃ s : ℤˣ, A.col j = (s : ℤ) • U.col l := by
    obtain ⟨l,e⟩ := (h j).resolve_left (z j)
    rcases e with a|a
    · exact ⟨l,1,by simp [a]⟩
    exact ⟨l,-1,by simp [a]⟩
  choose f s e using ex
  have ha : A.IsTotallyUnimodular := by
    apply change_signs (tu.submatrix id f) (fun _ ↦ 1) s
    intro i j
    simpa [mul_comm] using congrFun (e j) i
  exact (sign_iff_abs_le _).mp (by simpa using (Matrix.isTotallyUnimodular_iff _).mp ha d id id)

theorem stacked (tu : M.IsTotallyUnimodular) (ui : M.submatrix id I = 1)
    (pi : P.submatrix id I = 0) (hu : U.IsTotallyUnimodular)
    (u : ∃ L : Fin d → J, U.submatrix id L = 1)
    (h : ∀ z, Circuits.Circuit (Circuits.null M) z → RepresentsDir U (P *ᵥ z)) :
    (fromBlocks M 0 P U).IsTotallyUnimodular := by
  obtain ⟨L,ul⟩ := u
  apply stack_tu tu _ (RepresentsDir U) h as_col (det_from_directions hu)
  refine ⟨Sum.map I L,?_⟩
  ext (i|i) (j|j)
  · change M.submatrix id I i j = _
    rw [ui]
    simp [Matrix.one_apply]
  · simp
  · change P.submatrix id I i j = _
    rw [pi]
    simp
  change U.submatrix id L i j = _
  rw [ul]
  simp [Matrix.one_apply]

theorem split_stack {k : ℕ} {X : Mat ℤ d q}
    {V : Mat ℤ k q} {A : Mat ℤ k n} {w : ℕ} {T : Mat ℤ k w}
    (h : (fromBlocks M 0 (rjoin P A)
       ((rjoin X V).fromCols (rjoin (0 : Mat ℤ d w) T))).IsTotallyUnimodular) :
    (fromBlocks (grid M 0 P X) 0 (cjoin A V) T).IsTotallyUnimodular := by
  let f : Fin (p+d) ⊕ Fin k → Fin p ⊕ Fin (d+k) :=
    Sum.elim (Fin.addCases Sum.inl (Sum.inr ∘ Fin.castAdd k)) (Sum.inr ∘ Fin.natAdd d)
  let g : Fin (n+q) ⊕ Fin w → Fin n ⊕ (Fin q ⊕ Fin w) :=
    Sum.elim (Fin.addCases Sum.inl (Sum.inr ∘ Sum.inl)) (Sum.inr ∘ Sum.inr)
  convert h.submatrix f g using 1
  ext (i|i) (j|j)
  · induction i using Fin.addCases <;> induction j using Fin.addCases <;> simp [grid,f,g]
  · induction i using Fin.addCases <;> simp [f,g]
  · induction j using Fin.addCases <;> simp [f,g]
  simp [f,g]

end GroupOptimization.GeneralDeltaIP.Astra.Host
