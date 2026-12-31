import GeneralDeltaChallenges.WireContraction
import GeneralDeltaIP.RaiseSheet.Core
import GeneralDeltaIP.ConeWidth.Restriction

/-! # The regular core under wiring contraction

Keeping the core columns in the restricted coordinates yields the
same image as retaining the surviving columns in the original core.
Thus regularity is inherited by ordinary column restriction.
-/

namespace GroupOptimization.GeneralDeltaIP.Gain.Wiring

open Finset Matrix

variable {V U : Type} {N h : ℕ} {T : Matrix (Fin h) (Fin N) ℤ}
    {D : Wiring V N} {F B : Finset (Fin N)} {E : Wiring U F.card} {π : V → U}

theorem mem_keep {i : Fin F.card} : i ∈ keep F B ↔ F.orderEmbOfFin rfl i ∈ B := by
  simp [keep]

theorem image_keep (F B : Finset (Fin N)) :
    (keep F B).image (F.orderEmbOfFin rfl) = F ∩ B := by
  ext i
  constructor
  · intro hi
    obtain ⟨j, hj, rfl⟩ := mem_image.mp hi
    exact mem_inter.mpr ⟨F.orderEmbOfFin_mem rfl j, mem_keep.mp hj⟩
  intro hi
  obtain ⟨hf, hb⟩ := mem_inter.mp hi
  obtain ⟨j, rfl⟩ : i ∈ Set.range (F.orderEmbOfFin rfl) := by rw [range_orderEmbOfFin]; exact hf
  exact mem_image_of_mem _ (mem_keep.mpr hb)

theorem keep_regular (reg : Fits TUFamily (restrictCols B T)) (F : Finset (Fin N)) :
    Fits TUFamily (restrictCols (keep F B) (restrictCols F T)) := by
  have h := (fits_image (keep B F)).mp (ConeWidth.restrict_regular reg (keep B F))
  rw [fits_image, image_keep, inter_comm, ← image_keep B F]
  exact h

theorem QuotientMap.core (Q : D.QuotientMap F E π) (core : D.Core B) :
    E.Core (keep F B) := by
  intro i hi
  obtain ⟨src, dst⟩ := core _ (mem_keep.mp hi)
  rw [← Q.src, ← Q.dst, src, dst, Q.base]
  exact ⟨rfl, rfl⟩

end GroupOptimization.GeneralDeltaIP.Gain.Wiring
