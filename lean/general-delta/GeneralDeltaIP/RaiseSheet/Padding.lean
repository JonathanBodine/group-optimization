import GeneralDeltaChallenges.GroundModel
import GeneralDeltaIP.LiftPad.Results

/-! # Restoring coordinates of sheet terms

The same zero extension acts on integer words and on real height
combinations. It commutes with the inclusion of the integers into the
reals and places every restricted support at its image.
-/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Gain.RaiseSheet

open Finset Matrix

variable {N h : ℕ} {R : Type} [AddCommMonoid R] {F : Finset (Fin N)}

def pad (F : Finset (Fin N)) : (Fin F.card → R) →+ (Fin N → R) where
  toFun y i := if hi : i ∈ F then y ((F.orderIsoOfFin rfl).symm ⟨i, hi⟩) else 0
  map_zero' := by funext i; simp
  map_add' x y := by funext i; by_cases hi : i ∈ F <;> simp [hi]

theorem off (y : Fin F.card → R) : On F (pad F y) := by
  intro i hi
  simp [pad, hi]

theorem at_col (y : Fin F.card → R) (j) : pad F y (F.orderEmbOfFin rfl j) = y j := by
  let e := F.orderIsoOfFin rfl
  change (if hi : (e j).val ∈ F then y (e.symm ⟨(e j).val, hi⟩) else 0) = y j
  simp [(e j).property]

theorem restore {x : Fin N → R} (hx : On F x) : pad F (x ∘ F.orderEmbOfFin rfl) = x := by
  funext i
  by_cases hi : i ∈ F
  · obtain ⟨j, rfl⟩ : i ∈ Set.range (F.orderEmbOfFin rfl) := by rw [range_orderEmbOfFin]; exact hi
    exact at_col _ j
  exact (off _ i hi).trans (hx i hi).symm

theorem scale (p : ℝ) (y : Fin F.card → ℤ) :
    pad F (p • realGain y) = p • realGain (pad F y) := by
  funext i
  simp [pad, realGain]
  split <;> simp

variable {T : Matrix (Fin h) (Fin N) ℤ}

theorem word {y : Fin F.card → ℤ} (box : ∀ j, y j = 0 ∨ y j = 1)
    (ker : restrictCols F T *ᵥ y = 0) :
    On F (pad F y) ∧ (∀ i, pad F y i = 0 ∨ pad F y i = 1) ∧ T *ᵥ pad F y = 0 := by
  refine ⟨off _, fun i ↦ ?_, ?_⟩
  · by_cases hi : i ∈ F
    · obtain ⟨j, rfl⟩ : i ∈ Set.range (F.orderEmbOfFin rfl) := by rw [range_orderEmbOfFin]; exact hi
      rw [at_col]
      exact box _
    exact .inl (off y i hi)
  rw [← restrict_int T (off y), show pad F y ∘ F.orderEmbOfFin rfl = y from funext (at_col y)]
  exact ker

theorem cone {B : Finset (Fin F.card)} {u : Fin F.card → ℝ}
    (hu : Cone (restrictCols F T) B u) : Cone T (B.image (F.orderEmbOfFin rfl)) (pad F u) := by
  refine ⟨fun i hi ↦ ?_, fun i ↦ ?_, ?_⟩
  · by_cases mem : i ∈ F
    · obtain ⟨j, rfl⟩ : i ∈ Set.range (F.orderEmbOfFin rfl) := by rw [range_orderEmbOfFin]; exact mem
      rw [at_col]
      exact hu.1 j fun e ↦ hi (mem_image_of_mem _ e)
    exact off u i mem
  · by_cases mem : i ∈ F
    · obtain ⟨j, rfl⟩ : i ∈ Set.range (F.orderEmbOfFin rfl) := by rw [range_orderEmbOfFin]; exact mem
      rw [at_col]
      exact hu.2.1 j
    exact (off u i mem).ge
  rw [← restrict_real T (off u), show pad F u ∘ F.orderEmbOfFin rfl = u from funext (at_col u)]
  exact hu.2.2

end GroupOptimization.GeneralDeltaIP.Gain.RaiseSheet
