import GeneralDeltaChallenges.PathSlotTable

/-! # Preserving coincidences at an exceptional occurrence -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.PathSlots

open Finset Matrix Module Function
open GroupSFM GroupSFM.Machine GroupConstrainedIP PathCube PathTest BinaryCode PathMarks
open scoped Classical

variable {s r n m k : ℕ} {g : Fin m → Fin k} {T : Task s r n m}
    {b : Fin s → Bool} {x : Fin s → Fin m → Bits r}

structure Links (k m : ℕ) where
  cls : Fin k → Fin k
  root : Fin k → Fin m
  used : Fin k → Finset (Fin k × Fin k)
  first : Fin k × Fin k → Fin m
  last : Fin k × Fin k → Fin m

def Links.offset (h : Links k m) (z : Fin m → Bits r) (u : Fin k) :=
  z (h.root u) + ∑ e ∈ h.used u, (z (h.first e) - z (h.last e))

def Links.relative (h : Links k m) (g : Fin m → Fin k) (z : Fin m → Bits r) (j : Fin m) :=
  z j - h.offset z (g j)

def Exceptional : Prop :=
  ∀ {r n m k : ℕ} {g : Fin m → Fin k} {t : Trial r n m} {y : Fin m → Bits r},
    0 < m → fits g t y → ∃ h : Links k m,
      PathBundle.valid t.U (Matrix.of (h.relative g t.z))ᵀ (h.cls ∘ g) ∧
      ∀ v : Fin k → Bits r, merges y (fun j ↦ v (h.cls (g j)) + h.relative g t.z j)

end GroupOptimization.GeneralDeltaIP.PathSlots
