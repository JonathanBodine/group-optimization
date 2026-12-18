import GroupOptimization.Circuits.Height
import GroupOptimization.Circuits.Lift

/-!
# Primitive circuit entries are bounded by normalized maximal minors

Paper II, Lemma E.2, second assertion. A lift gives a vector v of the
actual minors, up to signs. Instead of invoking Bézout coefficients,
take gcds in the equations |gᵢ| |vⱼ| = |vᵢ| |gⱼ|. Primitivity of g
then identifies the correct scale simultaneously at all coordinates.
-/

namespace GroupOptimization.Circuits

open Finset Matrix

variable {ι : Type} [Fintype ι] {U : Submodule ℝ (ι → ℝ)}
variable {g v : ι → ℤ} {a : ℝ}

/-- An integral point on a primitive circuit line has scale equal in
absolute value to its own content. -/
theorem Circuit.content (hg : Circuit U g) (he : realVec v = a • realVec g) (i : ι) :
    (v i).natAbs = (g i).natAbs * univ.gcd (fun j ↦ (v j).natAbs) := by
  have hv (j : ι) : (v j : ℝ) = a * g j := congrFun he j
  have hc (j : ι) : (v i).natAbs * (g j).natAbs = (g i).natAbs * (v j).natAbs := by
    rw [← Int.natAbs_mul, ← Int.natAbs_mul]
    apply congrArg Int.natAbs
    apply Int.cast_injective (α := ℝ)
    rw [Int.cast_mul, Int.cast_mul, hv, hv]
    ring
  have hh := Finset.gcd_congr (s₁ := univ) rfl fun j _ ↦ hc j
  simpa only [Finset.gcd_mul_left, normalize_eq, hg.primitive, mul_one] using hh

/-- The primitive circuit bound already follows from a column presentation.
We never need to find equations for the subspace. -/
theorem circuit_of_frame {r : ℕ} {A : Matrix ι (Fin r) ℤ} (ha : Full A)
    (hg : Circuit (columns A) g) (i : ι) : (g i).natAbs ≤ height A := by
  obtain ⟨d, a, ha0, he, hv⟩ := lift_minors ha hg
  let v := A *ᵥ d
  let D := univ.gcd (magn A)
  have hD : D ≠ 0 := content_ne_zero ha.nonzero
  have hd : D ∣ univ.gcd fun j ↦ (v j).natAbs := by
    refine Finset.dvd_gcd fun j _ ↦ ?_
    obtain ⟨f, hf⟩ := hv j
    rw [show (v j).natAbs = magn A f from hf]
    exact gcd_dvd (mem_univ _)
  have hn : v ≠ 0 := by
    intro hz
    have hw : realVec v ≠ 0 := he.symm ▸ smul_ne_zero ha0.ne' hg.elementary.ne
    exact hw (realVec_eq_zero.mpr hz)
  have hp : 0 < univ.gcd (fun j ↦ (v j).natAbs) := by
    obtain ⟨j, hj⟩ := exists_coord hn
    exact Nat.pos_of_ne_zero (content_ne_zero ⟨j, Int.natAbs_ne_zero.mpr hj⟩)
  obtain ⟨f, hf⟩ := hv i
  apply Nat.le_of_mul_le_mul_left _ (Nat.pos_of_ne_zero hD)
  calc
    D * (g i).natAbs ≤ univ.gcd (fun j ↦ (v j).natAbs) * (g i).natAbs :=
      Nat.mul_le_mul_right _ (Nat.le_of_dvd hp hd)
    _ = (v i).natAbs := by rw [mul_comm, hg.content he]
    _ = magn A f := hf
    _ ≤ D * height A := entry_le _ _

/-- Paper II, Lemma E.2, entry bound for every rational subspace. -/
theorem circuit_bound (h : Stable U) (hg : Circuit U g) (i : ι) :
    (g i).natAbs ≤ mu U := by
  obtain ⟨r, A, ha, rfl⟩ := h.frame
  rw [ha.mu_eq]
  exact circuit_of_frame ha hg i

end GroupOptimization.Circuits
