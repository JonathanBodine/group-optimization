import GeneralDeltaChallenges.PortPanel
import GeneralDeltaIP.PortExpand.Results
import GeneralDeltaIP.Replication.Read

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.PortMap

open Matrix PortMinor Replication

private theorem row_mul {n N r : ℕ} (H : Matrix (Fin r) (Fin n) ℤ)
    (X : Matrix (Fin n) (Fin N) ℤ) (i : Fin r) :
    ((H * X).map (Int.castRingHom ℚ)).row i =
      ((H.map (Int.castRingHom ℚ)).row i) ᵥ* overQ X := by
  funext j
  exact (Int.castRingHom ℚ).map_vecMul X (H.row i) j

theorem forward : Forward := by
  intro I Y _ _ E _ p D n N f r σ e F ok H
  unfold code coefficients copies Cap.rowSpace
  simp only [Submodule.map_span, ← Set.range_comp]
  apply congrArg (Submodule.span ℚ)
  apply congrArg Set.range
  funext i
  exact (row_mul H F.X i).trans (ok.2.1 _)

private theorem private_space {I Y : Type} [Fintype I] [Fintype Y]
    {E : I → Type} [∀ i, Fintype (E i)] {p : I → ℕ} (D : Boards E p)
    {n f : ℕ} (e : Fin n ≃ Labels E Y) (ρ : Fin f ≃ Rows p) :
    Cap.rowSpace ((privateMat (base D) Y).submatrix ρ e) = copies (core ℚ D) e := by
  let A : Matrix (Fin 0) (Ports I Y) ℚ := 0
  have zero : Display.space A = ⊥ := by
    rw [Display.space, Set.range_eq_empty, Submodule.span_empty]
  have eq := expand (D := D) A
  rw [zero, rebuild, Submodule.map_bot, sup_bot_eq] at eq
  rw [← eq, Cap.rowSpace, copies, Display.space, Submodule.map_span, ← Set.range_comp]
  apply congrArg (Submodule.span ℚ)
  have row (i : Fin f) :
      (((privateMat (base D) Y).submatrix ρ e).map (Int.castRingHom ℚ)).row i =
        read ℚ e ((expanded (parts D A) (plain A)).row (.inr (ρ i))) := by
    funext j
    rw [read_apply, Matrix.row_apply, Matrix.map_apply, Matrix.submatrix_apply]
    cases e j with
    | inl l =>
      by_cases h : (ρ i).1 = l.1 <;>
        simp [privateMat, base, expanded, privateRows, parts, h]
    | inr l => simp [privateMat, expanded]
  ext x
  constructor
  · rintro ⟨i,rfl⟩
    exact ⟨.inr (ρ i), (row i).symm⟩
  rintro ⟨i|s,rfl⟩
  · exact Fin.elim0 i
  obtain ⟨i,rfl⟩ := ρ.surjective s
  exact ⟨i,row i⟩

theorem backward : Backward := by
  intro I Y _ _ E _ p D n N f t σ e F ok A
  obtain ⟨ρ,hρ⟩ := ok.1
  rw [Panel.space, hρ, output, rebuild, copies, Submodule.map_sup, private_space]
  refine congrArg (fun V ↦ copies (core ℚ D) e ⊔ V) ?_
  unfold Panel.back Cap.rowSpace Actual.readings copies
  simp only [Submodule.map_span, ← Set.range_comp]
  apply congrArg (Submodule.span ℚ)
  apply congrArg Set.range
  funext i
  exact (row_mul Aᵀ F.Y i).trans (ok.2.2 _)

end GroupOptimization.GeneralDeltaIP.PortMap
