import GroupOptimization.DeltaModularIP.Shared.Jump.Extraction
import GroupOptimization.DeltaModularIP.UniqueMinorPartitions.Definitions

noncomputable section

namespace GroupOptimization.DeltaModularIP

open Function Matrix Module
open scoped Classical
open UniqueMinor

/-- The extraction proof also works for an empty border or zero repetitions.
These endpoints occur in the uniform family used in Corollary D.35. -/
theorem longJumpPaths_aux_all (h n m : ℕ) (_hn : 3 ≤ n) :
    ∃ w : ℕ, ∀ {R C S T : Type} [Fintype R] [Fintype C] [Fintype S] [Fintype T]
      (B : ChartData R C S T), BorderedChart h B → w < pathWidth (identityRowSpace B.A) →
      ∃ (L : Blocks n (n - 1) S T) (rows : Fin m → Fin n → R) (cols : Fin m → Fin (n - 1) → C),
        Homogeneous B L rows cols ∧ L.Bplus + L.Bminus = Ψ n := by
  cases n with
  | zero => omega
  | succ d =>
    obtain ⟨w, extract⟩ := Shared.Jump.extraction h d m (by omega)
    refine ⟨w, ?_⟩
    intro R C S T _ _ _ _ B good wide
    rw [widthChart B] at wide
    obtain ⟨rows, cols, L, ir, ic, rep, path⟩ :=
      extract (asChart B) good.1 good.2.1 (validChart B good.2.2) wide
    let F : Blocks (d + 1) d S T :=
      ⟨of L.middle.entry, of L.upper, of L.lower, of L.middle.out, (of L.middle.feed)ᵀ⟩
    refine ⟨F, rows, cols, ⟨ir, ic, ?_, ?_, ?_⟩, ?_⟩
    · exact congrArg (fun Z ↦ of Z.entry) rep
    · exact congrArg (fun Z ↦ of Z.out) rep
    · exact congrArg (fun Z ↦ (of Z.feed)ᵀ) rep
    · ext i j
      have bit : ∀ a b : ZMod 2, a + b = if a ≠ b then 1 else 0 := by decide
      change L.upper i j + L.lower i j = _
      rw [bit]
      have arc := path i j
      simp only [Shared.Jump.arc, Fin.ext_iff, Fin.val_castSucc, Fin.val_succ] at arc
      simp only [arc, Ψ, Matrix.of_apply]

end GroupOptimization.DeltaModularIP
end
