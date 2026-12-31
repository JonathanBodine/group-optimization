import GeneralDeltaChallenges.WordSplit
import GroupOptimization.GroupConstrainedIP.Lemmas.IntegralBases
import GroupOptimization.TU.Basic

/-! # Stability of a bounded stack under signs and repeated columns -/

namespace GroupOptimization.GeneralDeltaIP.Gain

open Matrix

variable {N n h r d : ℕ} {T : Matrix (Fin h) (Fin N) ℤ}
  {W : Matrix (Fin r) (Fin N) ℤ}

/-- The stacked pivot already witnesses row independence of the top block. -/
theorem BoundedStack.of_pivot (ht : T.IsTotallyUnimodular)
    (hp : ∃ I, ((fromRows T W).submatrix id I).det ≠ 0)
    (hb : ∀ I, ((fromRows T W).submatrix id I).det.natAbs ≤ d) :
    BoundedStack T W d := by
  refine ⟨ht, ?_, hp, hb⟩
  obtain ⟨I, hi⟩ := hp
  have hl : LinearIndependent ℚ (overQ (fromRows T W)).row := by
    apply (GroupConstrainedIP.MinorBounds.independent_iff_square (overQ (fromRows T W))ᵀ).mpr
    refine ⟨I, ?_⟩
    rw [← transpose_submatrix, det_transpose]
    change (((fromRows T W).submatrix id I).map fun z ↦ (z : ℚ)).det ≠ 0
    rw [← Int.cast_det]
    exact_mod_cast hi
  exact hl.comp Sum.inl Sum.inl_injective

/-- Column repetitions may introduce zero minors. Surjectivity lets us
choose a representative for every original pivot column. -/
theorem BoundedStack.copies (b : BoundedStack T W d) {π : Fin n → Fin N}
    (hs : Function.Surjective π) :
    BoundedStack (T.submatrix id π) (W.submatrix id π) d := by
  apply BoundedStack.of_pivot (b.tu.submatrix id π)
  · obtain ⟨σ, hσ⟩ := hs.hasRightInverse
    obtain ⟨I, hi⟩ := b.pivot
    refine ⟨σ ∘ I, ?_⟩
    have he : (fromRows (T.submatrix id π) (W.submatrix id π)).submatrix id (σ ∘ I) =
        (fromRows T W).submatrix id I := by
      ext (i | i) j <;> simp [hσ _]
    rwa [he]
  · intro I
    have he : (fromRows (T.submatrix id π) (W.submatrix id π)).submatrix id I =
        (fromRows T W).submatrix id (π ∘ I) := by
      ext (i | i) j <;> rfl
    rw [he]
    exact b.bound _

namespace SignedCopies

variable {ι κ : Type} {s : Fin N → ℤ}

def orient (A : Matrix ι (Fin N) ℤ) (s : Fin N → ℤ) : Matrix ι (Fin N) ℤ :=
  Matrix.of fun i j ↦ A i j * s j

theorem orient_minor (A : Matrix ι (Fin N) ℤ) (hs : ∀ i, |s i| = 1)
    [Fintype κ] [DecidableEq κ] (I : κ → ι) (J : κ → Fin N) :
    |((orient A s).submatrix I J).det| = |(A.submatrix I J).det| := by
  have he : (orient A s).submatrix I J = A.submatrix I J * diagonal (s ∘ J) := by
    ext i j
    rw [mul_diagonal]
    rfl
  rw [he, det_mul, det_diagonal, abs_mul, Finset.abs_prod]
  simp [hs]

theorem orient_tu (ht : T.IsTotallyUnimodular) (hs : ∀ i, |s i| = 1) :
    (orient T s).IsTotallyUnimodular := by
  intro m I J hi hj
  rw [Polyhedra.sign_iff_abs_le, orient_minor T hs]
  exact (Polyhedra.sign_iff_abs_le _).mp (ht m I J hi hj)

theorem orient_mul (A : Matrix ι (Fin N) ℤ) (s y : Fin N → ℤ) :
    orient A s *ᵥ y = A *ᵥ (fun i ↦ s i * y i) := by
  ext i
  simp [orient, Matrix.mulVec, dotProduct, mul_assoc]

end SignedCopies

open SignedCopies

theorem BoundedStack.reorient (b : BoundedStack T W d) {s : Fin N → ℤ}
    (hs : ∀ i, |s i| = 1) : BoundedStack (orient T s) (orient W s) d := by
  have he : fromRows (orient T s) (orient W s) = orient (fromRows T W) s := by
    ext (i | i) j <;> rfl
  apply BoundedStack.of_pivot (orient_tu b.tu hs)
  · obtain ⟨I, hi⟩ := b.pivot
    exact ⟨I, by rw [he, ← abs_ne_zero, orient_minor _ hs]; exact abs_ne_zero.mpr hi⟩
  · intro I
    rw [he, ← Int.ofNat_le, Int.natCast_natAbs, orient_minor _ hs, ← Int.natCast_natAbs,
      Int.ofNat_le]
    exact b.bound _

end GroupOptimization.GeneralDeltaIP.Gain
