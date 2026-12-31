import GeneralDeltaIP.Replication.Read

/-! # The full normalized spectrum survives coordinate replication -/

namespace GroupOptimization.GeneralDeltaIP.Replication

open Matrix Cap

variable {ι κ : Type} {π : κ → ι} {r : ℕ} (A : Matrix (Fin r) ι ℤ)

/-- Selecting copies is the same as reading their original labels. Repeated
labels give zero and cause no problem for divisibility. -/
theorem magnitude_copies (π : κ → ι) (I : Fin r → κ) :
    magnitude (A.submatrix id π) I = magnitude A (π ∘ I) := rfl

variable [Fintype ι] [Fintype κ]

theorem content_copies (hπ : Function.Surjective π) :
    content (A.submatrix id π) = content A := by
  obtain ⟨σ,hσ⟩ := hπ.hasRightInverse
  apply Nat.dvd_antisymm
  · refine Finset.dvd_gcd fun I _ ↦ ?_
    have h := content_dvd (A.submatrix id π) (σ ∘ I)
    rwa [magnitude_copies,show π ∘ σ ∘ I = I from funext fun j ↦ hσ (I j)] at h
  exact Finset.dvd_gcd fun I _ ↦ content_dvd A (π ∘ I)

theorem normalized_copies (hπ : Function.Surjective π) (I : Fin r → κ) :
    normalized (A.submatrix id π) I = normalized A (π ∘ I) := by
  rw [normalized,magnitude_copies,content_copies A hπ,normalized]

theorem spectrum_copies (hπ : Function.Surjective π) (L : Submodule ℚ (ι → ℚ)) :
    spectrum (copies L π) = spectrum L := by
  obtain ⟨σ,hσ⟩ := hπ.hasRightInverse
  obtain ⟨B,hB⟩ := exists_presentation L
  rw [(presents hπ hB).spectrum_eq,hB.spectrum_eq]
  ext d
  constructor
  · rintro ⟨hne,I,rfl⟩
    exact ⟨hne,π ∘ I,(normalized_copies B hπ I).symm⟩
  rintro ⟨hne,I,rfl⟩
  refine ⟨hne,σ ∘ I,?_⟩
  rw [normalized_copies B hπ,show π ∘ σ ∘ I = I from funext fun j ↦ hσ (I j)]

theorem rho_copies (hπ : Function.Surjective π) (L : Submodule ℚ (ι → ℚ)) :
    rho (copies L π) = rho L := by
  rw [rho,spectrum_copies hπ,rho]

theorem atMost_copies_iff (hπ : Function.Surjective π) {L : Submodule ℚ (ι → ℚ)} {D : ℕ} :
    AtMost (copies L π) D ↔ AtMost L D := by
  rw [← rho_le_iff,rho_copies hπ,rho_le_iff]

/-- The promises that must be carried from a short equation matrix to a
replicated binary optimization call. -/
theorem preserves : Preserves :=
  fun _ hπ L ↦ ⟨spectrum_copies hπ L,modTwo_copies hπ L,d₂_copies hπ L⟩

end GroupOptimization.GeneralDeltaIP.Replication
