import GeneralDeltaChallenges.Pricing
import GeneralDeltaIP.Lattice.Binary
import GeneralDeltaIP.Replication.Spectrum

/-! # Carrying both structural promises through the pinned replication

We track the actual group order g and the reduced cap ⌊Δ/g⌋ before
weakening both bounds to Δ for the uniform call.
-/

namespace GroupOptimization.GeneralDeltaIP

open Matrix GroupSFM

namespace Pricing

variable {D g a D' g' a' : ℕ} {J : Center.Data}

theorem Eligible.mono (h : Eligible D g a J) (hd : D ≤ D') (hg : g ≤ g') (ha : a ≤ a') :
    Eligible D' g' a' J :=
  ⟨h.full,h.cap.mono hd,h.near.trans ha,h.order.trans hg,h.pins,h.integral⟩

theorem BinarySolverAt.restrict (h : BinarySolverAt D' g' a')
    (hd : D ≤ D') (hg : g ≤ g') (ha : a ≤ a') : BinarySolverAt D g a := by
  obtain ⟨q,d,e,run⟩ := h
  exact ⟨q,d,e,fun J hj ↦ run J (hj.mono hd hg ha)⟩

end Pricing

namespace Lattice.Factorization

open Pricing Replication

variable {k m n Δ a : ℕ} {C : Matrix (Fin m) (Fin n) ℤ}
  (F : Factorization C) {H : Matrix (Fin k) (Fin m) ℤ} {R : Labelling.{0} n}

theorem binary_eligible_sharp (hR : IsTable F.J R) (hH : Cap.Presents H (equations C))
    (hr : (overQ C).rank = n) (hΔ : ∀ I : Fin n → Fin m, (C.submatrix I id).det.natAbs ≤ Δ)
    (ha : d₂ (equations C) ≤ a) (ℓ u : Fin m → ℤ) (f : Fin n → ℤ) :
    Eligible (Δ / Cap.content Cᵀ) (Cap.content Cᵀ) a (F.binary H R ℓ u f) := by
  have hπ := Bits.label_surjective (width ℓ u)
  have hp := presents hπ hH
  refine ⟨hp.1,?_,?_,(F.shifted_order hR ℓ).le,?_,fun _ ↦ rfl⟩
  · change Cap.AtMost (Cap.rowSpace (H.submatrix id (Bits.label (width ℓ u)))) _
    rw [hp.2,atMost_copies_iff hπ]
    exact equations_atMost hr hΔ
  · change d₂ (Cap.rowSpace (H.submatrix id (Bits.label (width ℓ u)))) ≤ a
    rw [hp.2,d₂_copies hπ]
    exact ha
  · intro j
    by_cases hw : width ℓ u (Bits.label (width ℓ u) j) = 0
    · right
      left
      exact ⟨rfl,congrArg some (ite_eq_left hw)⟩
    left
    exact ⟨rfl,congrArg some (ite_eq_right hw)⟩

theorem binary_eligible (hR : IsTable F.J R) (hH : Cap.Presents H (equations C))
    (hr : (overQ C).rank = n) (hΔ : ∀ I : Fin n → Fin m, (C.submatrix I id).det.natAbs ≤ Δ)
    (ha : d₂ (equations C) ≤ a) (ℓ u : Fin m → ℤ) (f : Fin n → ℤ) :
    Eligible Δ Δ a (F.binary H R ℓ u f) :=
  (F.binary_eligible_sharp hR hH hr hΔ ha ℓ u f).mono
    (Nat.div_le_self _ _) (content_le hr hΔ) le_rfl

end Lattice.Factorization

end GroupOptimization.GeneralDeltaIP
