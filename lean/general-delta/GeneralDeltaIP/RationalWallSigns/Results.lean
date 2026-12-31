import GeneralDeltaChallenges.RationalWallOrientation
import GeneralDeltaIP.Cap.Bounds
import GeneralDeltaIP.Saturation.Basis

/-! # Reorienting rational coordinates preserves the spectrum and binary reduction -/

namespace GroupOptimization.GeneralDeltaIP.RationalWall

open Matrix Cap Saturation

variable {E : Type} {r : ℕ} (s : E → Bool)

private theorem twice (x : E → ℚ) : turn s (turn s x) = x := by
  funext e
  cases h : s e <;> simp [turn,h]

private def signAt (e : E) : ℤ := if s e then -1 else 1

private def oriented (A : Matrix (Fin r) E ℤ) :=
  Matrix.of fun i e ↦ A i e * signAt s e

private theorem magnitude_eq (A : Matrix (Fin r) E ℤ) :
    magnitude (oriented s A) = magnitude A := by
  funext I
  have eq : (oriented s A).submatrix id I =
      A.submatrix id I * diagonal (signAt s ∘ I) := by
    ext i j
    rw [mul_diagonal]
    rfl
  have unit (e : E) : |signAt s e| = 1 := by cases h : s e <;> simp [signAt,h]
  unfold magnitude
  apply (Nat.cast_injective (R := ℤ))
  rw [Int.natCast_natAbs,Int.natCast_natAbs,eq,det_mul,det_diagonal,abs_mul,Finset.abs_prod]
  simp [unit]

private theorem presents {A : Matrix (Fin r) E ℤ} {L : Submodule ℚ (E → ℚ)}
    (hA : Presents A L) : Presents (oriented s A) (L.map (turn s)) := by
  have rows : ((oriented s A).map (Int.castRingHom ℚ)).row =
      turn s ∘ (A.map (Int.castRingHom ℚ)).row := by
    funext i e
    cases h : s e <;> simp [turn,oriented,signAt,h]
  have inj : Function.Injective (turn s) :=
    Function.LeftInverse.injective (twice s)
  constructor
  · rw [rows]
    exact hA.1.map' (turn s) (LinearMap.ker_eq_bot.mpr inj)
  rw [← hA.2,rowSpace,rowSpace,Submodule.map_span,← Set.range_comp,rows]

private theorem mod_le (L : Submodule ℚ (E → ℚ)) : modTwo L ≤ modTwo (L.map (turn s)) := by
  intro x hx
  obtain ⟨z,hz,rfl⟩ := mem_modTwo.mp hx
  refine mem_modTwo.mpr ⟨fun e ↦ if s e then -z e else z e,⟨_,hz,?_⟩,?_⟩
  · funext e
    cases h : s e <;> simp [turn,h]
  funext e
  have neg : ∀ y : ZMod 2, -y = y := by decide
  cases h : s e <;> simp [neg]

theorem reorient : Reorient := by
  intro E _ s L
  constructor
  · obtain ⟨A,hA⟩ := exists_presentation L
    rw [(presents s hA).spectrum_eq,hA.spectrum_eq]
    simp only [matrixSpectrum,normalized,content,magnitude_eq]
  have eq : (turn s).comp (turn s) = LinearMap.id := LinearMap.ext (twice s)
  refine le_antisymm ?_ (mod_le s L)
  simpa only [← Submodule.map_comp,eq,Submodule.map_id] using mod_le s (L.map (turn s))

end GroupOptimization.GeneralDeltaIP.RationalWall
