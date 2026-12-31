import GeneralDeltaChallenges.Packing

/-!
# Packing in the physical binary reduction

The labels are the rows of the input matrix. Reduce those rows directly
modulo two, allowing the rank to drop. The determinant bound in
a99b5ad95b383cc5(1) applies before dividing out the content.
-/

set_option autoImplicit false

namespace GroupOptimization.GeneralDeltaIP

open Binary Matrix Replication

/-- A minor splitting into `s` nonregular summands forces a nonzero full
minor of the original integer matrix divisible by `2 ^ s`. -/
def PhysicalPacking : Prop :=
  ∀ {ι κ η : Type} [Fintype ι] {r : ℕ} (A : Matrix ι (Fin r) ℤ)
    (V : Submodule (ZMod 2) (κ → ZMod 2)) (e : η ≃ κ) (s : ℕ),
    (A.map (Int.castRingHom ℚ)).rank = r → Minor (rowSpace Aᵀ) V →
    NonregularSum (copies V e) s →
      ∃ I : Fin r → ι, (A.submatrix I id).det ≠ 0 ∧ 2 ^ s ∣ (A.submatrix I id).det.natAbs

/-- At raw cap three, every two-way direct sum decomposition of a
physical binary minor has at least one regular summand. -/
def PhysicalCapThreePacking : Prop :=
  ∀ {ι κ η θ : Type} [Fintype ι] {r : ℕ} (A : Matrix ι (Fin r) ℤ)
    (V : Submodule (ZMod 2) (κ → ZMod 2)) (e : η ⊕ θ ≃ κ)
    (X : Submodule (ZMod 2) (η → ZMod 2)) (Y : Submodule (ZMod 2) (θ → ZMod 2)),
    (A.map (Int.castRingHom ℚ)).rank = r →
    (∀ I : Fin r → ι, (A.submatrix I id).det.natAbs ≤ 3) →
    Minor (rowSpace Aᵀ) V → copies V e = directSum X Y → Regular X ∨ Regular Y

end GroupOptimization.GeneralDeltaIP
