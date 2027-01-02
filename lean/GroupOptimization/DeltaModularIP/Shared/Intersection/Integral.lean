import GroupOptimization.DeltaModularIP.Shared.IntegerProgramming.Gap
import GroupOptimization.DeltaModularIP.Shared.Intersection.Laplace
import Mathlib.Data.Nat.Choose.Bounds

/-! # Every integral lattice basis has content one

A primitive presentation has rows in the lattice, so it factors through
the prescribed basis over the integers. Every common divisor of the
basis minors therefore divides the primitive content.
-/

set_option autoImplicit false

namespace GroupOptimization.DeltaModularIP.Shared.Intersection

open Matrix Module Saturation Submodule Cap

variable {ι : Type} [Fintype ι] {L : Submodule ℚ (ι → ℚ)} {k : ℕ}

noncomputable def rows (b : Basis (Fin k) ℤ (integralPoints L)) : Matrix (Fin k) ι ℤ :=
  Matrix.of fun i j => (b i).val j

theorem presents_rows (b : Basis (Fin k) ℤ (integralPoints L)) : Presents (rows b) L := by
  have h : ((rows b).map (Int.castRingHom ℚ)).row = L.subtype ∘ rationalBasis b := by
    funext i j
    rw [Function.comp_apply, rationalBasis_apply]
    rfl
  constructor
  · rw [h]
    exact (rationalBasis b).linearIndependent.map' _ (LinearMap.ker_eq_bot.mpr L.subtype_injective)
  · rw [rowSpace, h, Set.range_comp, ← map_span, Basis.span_eq, map_subtype_top]

omit [Fintype ι] in
private theorem factor_rows (b : Basis (Fin k) ℤ (integralPoints L)) {A : Matrix (Fin k) ι ℤ}
    (ha : Presents A L) : ∃ C : Matrix (Fin k) (Fin k) ℤ, A = C * rows b := by
  have hm (i : Fin k) : A.row i ∈ integralPoints L := by
    rw [← ha.2]
    exact subset_span ⟨i, rfl⟩
  let u : Fin k → integralPoints L := fun i => ⟨A.row i, hm i⟩
  let C : Matrix (Fin k) (Fin k) ℤ := Matrix.of fun i j => b.repr (u i) j
  refine ⟨C, ?_⟩
  ext i j
  have he := congrArg (integralPoints L).subtype (b.sum_repr (u i))
  rw [map_sum] at he
  simpa [Matrix.mul_apply, C, rows, Finset.sum_apply, u] using (congrFun he j).symm

theorem primitive_rows (b : Basis (Fin k) ℤ (integralPoints L)) : content (rows b) = 1 := by
  have ex := exists_primitive_presentation L
  rw [(presents_rows b).dim] at ex
  obtain ⟨A, ha, hc⟩ := ex
  obtain ⟨C, rfl⟩ := factor_rows b ha
  apply Nat.eq_one_of_dvd_one
  rw [← hc]
  apply Finset.dvd_gcd
  intro I _
  rw [magnitude, submatrix_mul _ _ _ id _ Function.bijective_id, submatrix_id_id, det_mul,
    Int.natAbs_mul]
  exact dvd_mul_of_dvd_right (content_dvd (rows b) I) _

end GroupOptimization.DeltaModularIP.Shared.Intersection

/-! # The cap on an arbitrary indexing of a lattice basis -/

set_option autoImplicit false

namespace GroupOptimization.DeltaModularIP.Shared.Intersection

open Matrix Module Saturation Cap

variable {ι J : Type} [Fintype ι] [Fintype J] [DecidableEq J]
  {L : Submodule ℚ (ι → ℚ)} (b : Basis J ℤ (integralPoints L))

private theorem normalized_reindex (I : J → ι) :
    (Matrix.of fun i j : J => (b i : ι → ℤ) (I j)).det.natAbs =
      normalized (rows (b.reindex (Fintype.equivFin J))) (I ∘ (Fintype.equivFin J).symm) := by
  rw [normalized, primitive_rows, Nat.div_one, magnitude,
    ← det_submatrix_equiv_self (Fintype.equivFin J).symm]
  congr 2
  ext i j
  simp [rows, Basis.reindex_apply]

theorem maximal_bound (I : J → ι) :
    (Matrix.of fun i j : J => (b i : ι → ℤ) (I j)).det.natAbs ≤ rho L := by
  rw [normalized_reindex]
  exact (presents_rows _).atMost_iff.mp (rho_le_iff.mp le_rfl) _

theorem attains : ∃ I : J → ι,
    (Matrix.of fun i j : J => (b i : ι → ℤ) (I j)).det.natAbs = rho L := by
  have h := rho_mem_spectrum L
  rw [(presents_rows (b.reindex (Fintype.equivFin J))).spectrum_eq] at h
  obtain ⟨_, I, hI⟩ := h
  refine ⟨I ∘ Fintype.equivFin J, ?_⟩
  rw [normalized_reindex, Function.comp_assoc, Equiv.self_comp_symm, Function.comp_id]
  exact hI

theorem nested :
    (∀ {ι : Type} [Fintype ι] {L X : Submodule ℚ (ι → ℚ)} {k : ℕ}, L ≤ X →
      ∀ b : Basis (Fin k) ℤ (integralPoints L),
      ∃ a : ℕ, k + a = finrank ℚ X ∧
        ∃ B : Basis (Fin k ⊕ Fin a) ℤ (integralPoints X),
          ∀ i, (B (.inl i) : ι → ℤ) = (b i : ι → ℤ)) ∧
    (∀ {ι J : Type} [Fintype ι] [Fintype J] [DecidableEq J] {L : Submodule ℚ (ι → ℚ)}
      (b : Basis J ℤ (integralPoints L)),
      (∀ I : J → ι, (Matrix.of fun i j : J => (b i : ι → ℤ) (I j)).det.natAbs ≤ Cap.rho L) ∧
      ∃ I : J → ι, (Matrix.of fun i j : J => (b i : ι → ℤ) (I j)).det.natAbs = Cap.rho L) :=
  ⟨fun h b => extend h b, fun b => ⟨maximal_bound b, attains b⟩⟩

end GroupOptimization.DeltaModularIP.Shared.Intersection

/-! # Integer pivots and the joint determinant bound -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Intersection

open Matrix Module Saturation Cap

variable {ι J K A B : Type} {L X Y : Submodule ℚ (ι → ℚ)}

theorem display_det [Fintype J] [DecidableEq J] (b : Basis J ℤ (integralPoints L)) (I : J → ι) :
    |((display b).submatrix id I).det| =
      ((Matrix.of fun i j : J ↦ (b i).val (I j)).det.natAbs : ℚ) := by
  let M := Matrix.of fun i j : J ↦ (b i).val (I j)
  have he : (display b).submatrix id I = M.map fun x ↦ (x : ℚ) := rfl
  rw [he,← Int.cast_det,← Int.cast_abs,← Int.natCast_natAbs,Int.cast_natCast]

/-- A nonzero joint pivot has magnitude at least one. The last rows need
not be a saturated lattice basis of the sum for this inequality. -/
theorem joint_unit [Fintype K] [Fintype A] [Fintype B] [DecidableEq K]
    [DecidableEq A] [DecidableEq B]
    (z : Basis K ℤ (integralPoints L)) (x : Basis (K ⊕ A) ℤ (integralPoints X))
    (y : Basis (K ⊕ B) ℤ (integralPoints Y)) (e : K ⊕ A ⊕ B → ι)
    (h : ((fromRows (display z) (fromRows (tail x) (tail y))).submatrix id e).det ≠ 0) :
    1 ≤ |((fromRows (display z) (fromRows (tail x) (tail y))).submatrix id e).det| := by
  let Z : Matrix K ι ℤ := Matrix.of fun i ↦ (z i).val
  let P : Matrix A ι ℤ := Matrix.of fun i ↦ (x (.inr i)).val
  let Q : Matrix B ι ℤ := Matrix.of fun i ↦ (y (.inr i)).val
  let M := (fromRows Z (fromRows P Q)).submatrix id e
  have he : (fromRows (display z) (fromRows (tail x) (tail y))).submatrix id e =
      M.map fun a ↦ (a : ℚ) := by
    ext (i | i | i) j <;> rfl
  rw [he,← Int.cast_det] at h ⊢
  have hn : M.det ≠ 0 := by exact_mod_cast h
  exact_mod_cast Int.one_le_abs hn

variable [Fintype ι] [Fintype K] [Fintype A] [Fintype B] [DecidableEq K]
  [DecidableEq A] [DecidableEq B]

theorem display_bound [Fintype J] [DecidableEq J] (b : Basis J ℤ (integralPoints L)) (I : J → ι) :
    |((display b).submatrix id I).det| ≤ (rho L : ℚ) := by
  rw [display_det]
  exact_mod_cast maximal_bound b I

theorem bound_of_bases (z : Basis K ℤ (integralPoints (X ⊓ Y)))
    (x : Basis (K ⊕ A) ℤ (integralPoints X)) (y : Basis (K ⊕ B) ℤ (integralPoints Y))
    (hx : ∀ i, (x (.inl i)).val = (z i).val) (hy : ∀ i, (y (.inl i)).val = (z i).val) :
    rho (X ⊓ Y) ≤ (Fintype.card A + Fintype.card B).choose (Fintype.card A) * rho X * rho Y := by
  obtain ⟨I,hI⟩ := attains z
  have he : |((display z).submatrix id I).det| = (rho (X ⊓ Y) : ℚ) := by
    rw [display_det,hI]
  have hz : ((display z).submatrix id I).det ≠ 0 := by
    apply abs_pos.mp
    rw [he]
    exact_mod_cast rho_pos _
  obtain ⟨J,hJ⟩ := extend_pivot _ _ I hz (independent_joint z x y hx hy)
  have hu := joint_unit z x y (Sum.elim I J) hJ
  have h := shared_bound (display z) (tail x) (tail y) I J (rho X) (rho Y)
    (by positivity) (by positivity) hz
    (by rw [decompose z x hx]; exact display_bound x)
    (by rw [decompose z y hy]; exact display_bound y)
  have hh := (le_mul_of_one_le_right (abs_nonneg _) hu).trans h
  rw [he] at hh
  exact_mod_cast hh

end GroupOptimization.DeltaModularIP.Shared.Intersection

end

/-! # The binomial cap estimate and its fixed-distance version -/

namespace GroupOptimization.DeltaModularIP.Shared.Intersection

open Module Submodule Saturation Binary Cap

theorem estimate :
    ∀ {ι : Type} [Fintype ι] (X Y : Submodule ℚ (ι → ℚ)),
      let a := finrank ℚ ↥(X ⊔ Y) - finrank ℚ X
      let b := finrank ℚ ↥(X ⊔ Y) - finrank ℚ Y
      rho (X ⊓ Y) ≤ (a + b).choose a * rho X * rho Y := by
  intro ι inst X Y a b
  let z := Module.finBasis ℤ (integralPoints (X ⊓ Y))
  obtain ⟨p,hp,x,hx⟩ := extend inf_le_left z
  obtain ⟨q,hq,y,hy⟩ := extend inf_le_right z
  rw [finrank_integralPoints] at hp hq
  have hs := finrank_sup_add_finrank_inf_eq X Y
  have h := bound_of_bases z x y hx hy
  simp only [Fintype.card_fin] at h
  rw [show a = q by unfold a; omega, show b = p by unfold b; omega,
    Nat.choose_symm_add, Nat.add_comm q p]
  exact h

theorem bound_of_distance {ι : Type} [Fintype ι] (X Y : Submodule ℚ (ι → ℚ))
    {k : ℕ} (hd : distance X Y ≤ k) :
    rho (X ⊓ Y) ≤ (2*k).choose k * rho X * rho Y := by
  have hs := finrank_sup_add_finrank_inf_eq X Y
  unfold distance at hd
  apply (estimate X Y).trans
  apply Nat.mul_le_mul_right
  apply Nat.mul_le_mul_right
  exact (Nat.choose_le_choose _ (show
    (finrank ℚ ↥(X ⊔ Y) - finrank ℚ X) + (finrank ℚ ↥(X ⊔ Y) - finrank ℚ Y) ≤ 2*k
    by omega)).trans (by
      have h := Nat.choose_le_middle (finrank ℚ ↥(X ⊔ Y) - finrank ℚ X) (2*k)
      rwa [show 2*k/2 = k by omega] at h)

/-- Duality gives the same estimate for the sum. -/
theorem distanceBound :
    ∀ {ι : Type} [Fintype ι] (X Y : Submodule ℚ (ι → ℚ)) (k : ℕ),
      distance X Y ≤ k →
        max (rho (X ⊓ Y)) (rho (X ⊔ Y)) ≤ (2*k).choose k * rho X * rho Y := by
  intro ι inst X Y k hd
  refine max_le (bound_of_distance X Y hd) ?_
  have hh := bound_of_distance (dual X) (dual Y) (k := k) (by rwa [distance_dual])
  rwa [← dual_sup,rho_dual,rho_dual,rho_dual] at hh

end GroupOptimization.DeltaModularIP.Shared.Intersection
