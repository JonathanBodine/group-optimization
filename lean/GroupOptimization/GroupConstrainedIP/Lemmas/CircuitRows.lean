import Challenges.GroupConstrainedIP.Lemmas.LinearData
import Challenges.GroupConstrainedIP.MatrixPromises

/-!
# A basis adapted to a circuit

The rows vanishing on the circuit, together with any one nonvanishing row,
have full column rank. When the maximal minors are ternary, the one nonzero
entry of the circuit on this basis is a unit by primitivity.
-/

noncomputable section
namespace GroupOptimization.GroupConstrainedIP.CircuitRows
open Matrix Polyhedra IP Circuits
open scoped Classical

variable {n p k : ℕ} {D : Mat ℤ k n}

private theorem basis_rows {I : Type} [Fintype I] (A : Matrix I (Fin n) ℝ)
    (hk : ∀ v, A *ᵥ v = 0 → v = 0) :
    ∃ r : Fin n → I, (A.submatrix r id).det ≠ 0 := by
  have hker : LinearMap.ker A.mulVecLin = ⊥ :=
    eq_bot_iff.mpr fun v hv ↦ hk v hv
  obtain ⟨T, hT, _, hspan, hli⟩ := exists_linearIndepOn_extension
    (linearIndepOn_empty ℝ A.row) (Set.empty_subset Set.univ)
  have he := le_antisymm (Submodule.span_mono (R := ℝ) (Set.image_mono hT))
    (Submodule.span_le.mpr hspan)
  rw [Set.image_univ] at he
  have hc : Fintype.card T = Fintype.card (Fin n) := by
    have e := linearIndependent_iff_card_eq_finrank_span.mp hli
    have hr : Set.range (T.domRestrict A.row) = A.row '' T := by
      ext a
      exact ⟨fun ⟨i, hi⟩ ↦ ⟨i.1, i.2, hi⟩, fun ⟨i, hi, eq⟩ ↦ ⟨⟨i, hi⟩, eq⟩⟩
    change _ = Module.finrank ℝ (Submodule.span ℝ (Set.range (T.domRestrict A.row))) at e
    rw [hr, he, ← A.rank_eq_finrank_span_row] at e
    have hd := A.mulVecLin.finrank_range_add_finrank_ker
    rw [hker, finrank_bot, add_zero, Module.finrank_pi] at hd
    exact e.trans hd
  let e := Fintype.equivOfCardEq hc.symm
  let r : Fin n → I := (↑) ∘ e
  have hi : LinearIndependent ℝ (A.submatrix r id).row := hli.comp e e.injective
  exact ⟨r, ((Matrix.isUnit_iff_isUnit_det _).mp (Matrix.linearIndependent_row_iff_isUnit.mp hi)).ne_zero⟩

theorem unit_coordinate (hi : ∃ r : Fin n → Fin k, D.submatrix r id = 1)
    (ht : ∀ r : Fin n → Fin k, |(D.submatrix r id).det| ≤ 1)
    {f : Fin n → ℤ} (hc : Circuit (columns D) (D *ᵥ f)) :
    ∃ (r : Fin n → Fin k) (j : Fin n) (a : ℤ), |a| = 1 ∧
      |(D.submatrix r id).det| = 1 ∧ D.submatrix r id *ᵥ f = Pi.single j a := by
  obtain ⟨i,hi⟩ := hi
  have hinj : ∀ v, realMat D *ᵥ v = 0 → v = 0 := by
    intro v hv
    have h : realMat (D.submatrix i id) *ᵥ v = 0 := funext fun j ↦ congrFun hv (i j)
    rw [hi] at h
    change (Int.castRingHom ℝ).mapMatrix 1 *ᵥ v = 0 at h
    rwa [map_one, one_mulVec] at h
  let u := D *ᵥ f
  obtain ⟨i₀,h₀⟩ : ∃ i₀, u i₀ ≠ 0 := Function.ne_iff.mp hc.1
  let S := {b // u b = 0 ∨ b = i₀}
  let F := (realMat D).submatrix (Subtype.val : S → Fin k) id
  have hker (v : Fin n → ℝ) (hv : F *ᵥ v = 0) : v = 0 := by
    apply hinj
    by_contra h
    have he : Function.support (realMat D *ᵥ v) = Function.support u := by
      apply hc.2.2.2 _ h ⟨v,rfl⟩
      intro j hj hj'
      exact hj (congrFun hv ⟨j,Or.inl hj'⟩)
    have hs : i₀ ∈ Function.support (realMat D *ᵥ v) := he.symm ▸ (show i₀ ∈ Function.support u from h₀)
    exact hs (congrFun hv ⟨i₀,Or.inr rfl⟩)
  obtain ⟨r,hr⟩ := basis_rows F hker
  let m : Fin n → Fin k := Subtype.val ∘ r
  let B := D.submatrix m id
  have hn : B.det ≠ 0 := by
    intro h
    apply hr
    change (B.map fun x ↦ (x : ℝ)).det = 0
    rw [← Int.cast_det,h,Int.cast_zero]
  have hb : |B.det| = 1 := by have : |B.det| ≤ 1 := ht m; have := abs_pos.mpr hn; omega
  have hu : IsUnit B.det := Int.isUnit_iff.mpr (by have := abs_le.mp hb.le; omega)
  have hnz : B *ᵥ f ≠ 0 := by
    intro h
    have hf := Matrix.mulVec_injective_of_det_ne_zero hn (h.trans (B.mulVec_zero).symm)
    exact hc.1 (by rw [hf, mulVec_zero])
  obtain ⟨j,hj⟩ : ∃ j, (B *ᵥ f) j ≠ 0 := Function.ne_iff.mp hnz
  have hj' : m j = i₀ := (r j).property.resolve_left hj
  have he : B *ᵥ f = Pi.single j (u i₀) := by
    ext b
    change u (m b) = _
    rw [Pi.single_apply]
    split_ifs with h
    · rw [h,hj']
    · exact (r b).property.resolve_right fun he ↦ hn (det_zero_of_row_eq h
        (show B b = B j by change D (m b) = D (m j); rw [hj',show m b = i₀ from he]))
  let a := u i₀
  have he' : f = a • (B⁻¹ *ᵥ Pi.single j 1) := by
    have hp : Pi.single j (u i₀) = a • (Pi.single j (1 : ℤ) : Fin n → ℤ) := by
      ext b
      by_cases h : b = j <;> simp [h,a]
    have h := congrArg (B⁻¹ *ᵥ ·) he
    rwa [mulVec_mulVec, nonsing_inv_mul _ hu, one_mulVec,hp,mulVec_smul] at h
  have hd : a.natAbs ∣ Finset.univ.gcd (fun j ↦ (u j).natAbs) := by
    apply Finset.dvd_gcd
    intro b _
    change a.natAbs ∣ ((D *ᵥ f) b).natAbs
    rw [he',mulVec_smul,Pi.smul_apply,smul_eq_mul,Int.natAbs_mul]
    exact dvd_mul_right _ _
  rw [show Finset.univ.gcd (fun j ↦ (u j).natAbs) = 1 from hc.2.2.1,Nat.dvd_one] at hd
  exact ⟨m,j,a,by rw [← Int.natCast_natAbs,hd,Int.natCast_one],hb,he⟩

theorem det_cast (B : Mat ℤ n n) : (overQ B).det = (B.det : ℚ) :=
  (Int.cast_det B).symm

theorem product (A : Mat ℤ p n) (x : Vec ℤ n) : overQ A *ᵥ intVec ℚ x = intVec ℚ (A *ᵥ x) :=
  funext fun i ↦ ((Int.castRingHom ℚ).map_mulVec A x i).symm

theorem row_formula (A : Mat ℤ p n) (r : Fin n → Fin p) (x : Vec ℚ n) (i : Fin p) :
    ((A.submatrix r id).det : ℚ) * (overQ A *ᵥ x) i =
      ∑ j, ((A.submatrix (Function.update r j i) id).det : ℚ) * (overQ (A.submatrix r id) *ᵥ x) j := by
  let B := overQ (A.submatrix r id)
  have hv : B.adjugate *ᵥ B *ᵥ x = B.det • x := by
    rw [mulVec_mulVec, adjugate_mul, smul_mulVec, one_mulVec]
  have hdet (j : Fin n) : ((overQ A i) ᵥ* B.adjugate) j =
      ((A.submatrix (Function.update r j i) id).det : ℚ) := by
    have hrow : overQ (A.submatrix (Function.update r j i) id) = B.updateRow j (overQ A i) := by
      ext a b
      by_cases h : a = j <;> simp [B,overQ,h]
    rw [← det_cast,hrow,← cramer_transpose_apply, cramer_eq_adjugate_mulVec,
      ← adjugate_transpose, mulVec_transpose]
  simp_rw [← hdet]
  change _ = (overQ A i ᵥ* B.adjugate) ⬝ᵥ (B *ᵥ x)
  rw [← dotProduct_mulVec, hv, dotProduct_smul, smul_eq_mul, ← det_cast]
  rfl

end GroupOptimization.GroupConstrainedIP.CircuitRows
