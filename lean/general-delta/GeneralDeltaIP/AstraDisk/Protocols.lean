import GeneralDeltaIP.AstraDisk.Layers

/-! # Reconstruction from bottom and top steps -/

set_option autoImplicit false
noncomputable section
namespace GroupOptimization.GeneralDeltaIP.Astra.Disk

open Set Binary Relations Border Timed Signal
open scoped Classical

variable {R C S T : Type} {n m : ℕ} [Fintype R] [Fintype T]
    {P : Data R C S T} {Z : Set (R × Fin m)} {J : Set (C × Fin (m+1))}
    {p : Offset R T} {x : Bits R} {z : Bits T} {φ ψ : Fin (m+1) → Bits R}

lemma deterministic {cut : Fin m} (bottom : ∀ k < cut, determined P p Z J k k.succ)
    (top : ∀ k > cut, determined P p Z J k k.castSucc)
    (h : layerRules P p Z J x z φ) (g : layerRules P p Z J x z ψ) : φ = ψ := by
  have test (l) (k) {w} (hw : layerRules P p Z J x z w) (hk : (k,l) ∈ J) :
      value P p x z (w l) k = 0 := hw.2.2.2 _ hk
  have lower (l : Fin (m+1)) (lo : l.val ≤ cut.val) : φ l = ψ l := by
    induction l using Fin.induction with
    | zero => exact h.1.trans g.1.symm
    | succ k ih =>
      have lt : k < cut := by simp only [Fin.val_succ,Fin.val_castSucc] at *; omega
      apply bottom k lt x z _ _ _ (fun _ ↦ test _ _ h) (fun _ ↦ test _ _ g)
      intro i hi
      rw [← h.2.2.1 i k hi,← g.2.2.1 i k hi,ih (by simp only [Fin.val_succ,Fin.val_castSucc] at *; omega)]
  have upper (l : Fin (m+1)) (hi : cut.val+1 ≤ l.val) : φ l = ψ l := by
    induction l using Fin.reverseInduction
    · exact h.2.1.trans g.2.1.symm
    rename_i k ih
    have lt : k > cut := by simp only [Fin.val_succ,Fin.val_castSucc] at *; omega
    apply top k lt x z _ _ _ (fun _ ↦ test _ _ h) (fun _ ↦ test _ _ g)
    intro i hi
    rw [h.2.2.1 i k hi,g.2.2.1 i k hi,ih (by simp only [Fin.val_succ,Fin.val_castSucc] at *; omega)]
  funext l
  by_cases hl : l.val ≤ cut.val
  · exact lower _ hl
  exact upper _ (by omega)

theorem forbiddenProtocols : ForbiddenProtocols := by
  rintro R C S T _ _ _ P good p m cut Z J count read bottom top ⟨sol,quiet⟩
  obtain ⟨x,z,φ,h,nz⟩ := layerNonzero good (unpinned count read) sol
    (fun _ _ _ _ ↦ deterministic bottom top)
  exact nz (quiet _ _ _ h)

end GroupOptimization.GeneralDeltaIP.Astra.Disk
