import GeneralDeltaChallenges.OddChart
import GeneralDeltaIP.Saturation.OddMinor

/-! # Normalization on an arbitrary binary coordinate basis

Take a presentation of odd content. The prescribed binary basis selects
an odd determinant. Multiplying by the integral adjugate gives rows with
that common denominator and unit readings after reduction.
-/

set_option autoImplicit false

namespace GroupOptimization.GeneralDeltaIP.OddChart

open Module Matrix Cap Replication Saturation

variable {X : Type} {n : ℕ}

/-- Surjective reading in the correct dimension is also injective. -/
theorem read_injOn {K : Type} [Field K] [Fintype X] (U : Submodule K (X → K))
    (hd : finrank K U = n) (J : Fin n → X) (hJ : U.map (read K J) = ⊤) :
    Set.InjOn (read K J) (↑U) := by
  let f := (read K J).comp U.subtype
  have hs : Function.Surjective f := by
    intro v
    have hv : v ∈ U.map (read K J) := by rw [hJ]; exact Submodule.mem_top
    obtain ⟨x, hx, he⟩ := hv
    exact ⟨⟨x, hx⟩, he⟩
  have hi := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := f)
    (by rw [hd, finrank_pi, Fintype.card_fin])).mpr hs
  intro x hx y hy h
  exact congrArg Subtype.val (hi (a₁ := ⟨x, hx⟩) (a₂ := ⟨y, hy⟩) h)

theorem read_onto_of_rows {K : Type} [Field K] (U : Submodule K (X → K)) (J : Fin n → X)
    (hr : ∀ i, ∃ x ∈ U, ∀ j, x (J j) = if i = j then 1 else 0) :
    U.map (read K J) = ⊤ := by
  choose x hx he using hr
  apply top_unique
  intro v _
  refine ⟨∑ i, v i • x i, U.sum_mem fun i _ ↦ U.smul_mem _ (hx i), ?_⟩
  funext j
  change (∑ i, v i • x i) (J j) = v j
  simp [Finset.sum_apply, he]

private theorem normalized_rows {L : Submodule ℚ (X → ℚ)}
    {N : Matrix (Fin n) X ℤ} (hN : Presents N L) (J : Fin n → X)
    (hJ : ¬ 2 ∣ magnitude N J) :
    ∃ A : Matrix (Fin n) X ℚ, A.submatrix id J = 1 ∧ (∀ i, A.row i ∈ L) ∧
      ∀ i, ∃ x ∈ modTwo L, OddLift (A.row i) x ∧ ∀ j, x (J j) = if i = j then 1 else 0 := by
  let M := N.submatrix id J
  let d := M.det
  let C := M.adjugate * N
  have hd : (d : ZMod 2) = 1 := by
    apply (by decide : ∀ x : ZMod 2, x ≠ 0 → x = 1)
    change ((N.submatrix id J).det : ZMod 2) ≠ 0
    rw [Int.cast_det]
    exact (odd_magnitude_iff N J).mp hJ
  have hdq : (d : ℚ) ≠ 0 := by
    apply Int.cast_ne_zero.mpr
    intro he
    rw [he, Int.cast_zero] at hd
    exact zero_ne_one hd
  have hc : C.submatrix id J = d • (1 : Matrix (Fin n) (Fin n) ℤ) := by
    rw [show C = M.adjugate * N from rfl, submatrix_mul _ _ _ id _ Function.bijective_id,
      submatrix_id_id]
    exact adjugate_mul M
  have hcJ (i j) : C i (J j) = if i = j then d else 0 := by
    simpa [Matrix.one_apply] using congrArg (fun T ↦ T i j) hc
  have hcL (i) : (fun a ↦ (C i a : ℚ)) ∈ L := by
    rw [← hN.2, rowSpace_eq_range]
    change (C.map (Int.castRingHom ℚ)).row i ∈ _
    rw [show C = M.adjugate * N from rfl, Matrix.map_mul]
    exact ⟨(M.adjugate.map (Int.castRingHom ℚ)) i, by
      rw [mulVecLin_apply, mulVec_transpose]; rfl⟩
  let A := Matrix.of fun i a ↦ (d : ℚ)⁻¹ * (C i a : ℚ)
  refine ⟨A, ?_, fun i ↦ L.smul_mem (d : ℚ)⁻¹ (hcL i), ?_⟩
  · ext i j
    simp [A, hcJ, Matrix.one_apply, hdq]
  · intro i
    refine ⟨_, mem_modTwo.mpr ⟨C i, hcL i, rfl⟩, ⟨d, hd, C i, ?_, fun _ ↦ rfl⟩, ?_⟩
    · intro a
      change (C i a : ℚ) = d * ((d : ℚ)⁻¹ * (C i a : ℚ))
      rw [← mul_assoc, mul_inv_cancel₀ hdq, one_mul]
    · intro j
      simp [hcJ, hd]

variable [Fintype X]

theorem atBasis (L : Submodule ℚ (X → ℚ)) {n : ℕ} (hd : finrank ℚ L = n)
    (J : Fin n → X) (hJ : (modTwo L).map (read (ZMod 2) J) = ⊤) : At L J := by
  obtain ⟨r, N, hN, hc⟩ := exists_presentation_odd_content L
  have hr := hN.dim.symm.trans hd
  subst r
  have hj : ¬ 2 ∣ normalized N J := (odd_normalized_iff_binary_basis hN J).mpr hJ
  have ho : ¬ 2 ∣ magnitude N J := by
    rw [← content_mul_normalized N J, Nat.prime_two.dvd_mul]
    exact not_or.mpr ⟨hc, hj⟩
  obtain ⟨A, hp, ha, hx⟩ := normalized_rows hN J ho
  have hle : Display.space A ≤ L := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    exact ha i
  have htop : (Display.space A).map (read ℚ J) = ⊤ := by
    apply read_onto_of_rows
    intro i
    refine ⟨A.row i, Submodule.subset_span ⟨i, rfl⟩, ?_⟩
    intro j
    change A.submatrix id J i j = _
    rw [hp, Matrix.one_apply]
  have hq := read_injOn L hd J (top_unique (htop.ge.trans (Submodule.map_mono hle)))
  refine ⟨A, hp, le_antisymm hle ?_, hx, hq,
    read_injOn _ ((finrank_modTwo L).trans hd) J hJ⟩
  intro x hxl
  have hm : read ℚ J x ∈ (Display.space A).map (read ℚ J) := by
    rw [htop]
    exact Submodule.mem_top
  obtain ⟨y, hy, he⟩ := hm
  exact hq (hle hy) hxl he ▸ hy

theorem choose (L : Submodule ℚ (X → ℚ)) {n : ℕ} (hd : finrank ℚ L = n) :
    ∃ J : Fin n → X, At L J := by
  obtain ⟨r, N, hN, hi, _⟩ := exists_simultaneous_presentation L
  have hr := hN.dim.symm.trans hd
  subst r
  obtain ⟨J, hJ⟩ := exists_odd_minor hi
  refine ⟨J, atBasis L hd J ((odd_normalized_iff_binary_basis hN J).mp ?_)⟩
  rw [← content_mul_normalized N J, Nat.prime_two.dvd_mul] at hJ
  exact fun h ↦ hJ (.inr h)

theorem chart : Chart := by
  intro X _ L n hd
  exact ⟨choose L hd, atBasis L hd⟩

end GroupOptimization.GeneralDeltaIP.OddChart
