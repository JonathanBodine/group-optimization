import GeneralDeltaIP.Reading.Binary

/-!
# Pricing budget for the pivot construction

The equation matrix annihilates the image of the working vertex. Only
the distance to the lower corner contributes to the demand bound.
The original objective is handled separately by weight compression.
-/

namespace GroupOptimization.GeneralDeltaIP.Pivot.Data

open Matrix GroupSFM GroupSFM.Machine GroupOptimization.GeneralDeltaIP.Lattice Pricing

section Bounds

variable {I : Instance} {Δ : ℕ} (F : Data I) {R : Labelling.{0} I.n} {Q : Window.Query I Δ}

theorem entry_bound (hF : F.Valid Δ) (i j) : |F.H i j| ≤ ((2 * Δ : ℕ) : ℤ) := by
  rw [← Int.natCast_natAbs, Int.ofNat_le]
  exact hF.bound i j

theorem annihilates (hF : F.Valid Δ) (x : Fin I.n → ℚ) :
    overQ F.H *ᵥ (overQ I.A *ᵥ x) = 0 := by
  funext i
  have hi : (overQ F.H).row i ∈ I.kernel := by
    rw [← hF.presentation.2]
    exact Submodule.subset_span ⟨i, rfl⟩
  change (overQ I.A)ᵀ *ᵥ (overQ F.H).row i = 0 at hi
  change (overQ F.H).row i ⬝ᵥ (overQ I.A *ᵥ x) = 0
  rw [dotProduct_mulVec, ← mulVec_transpose, hi, zero_dotProduct]

theorem demand_bound (hF : F.Valid Δ) (hQ : Q.Valid) (i) :
    |(-(F.H *ᵥ Q.lower)) i| ≤ ((I.m * (2 * Δ) * (I.n * Δ) : ℕ) : ℤ) :=
  shifted_demand (F.entry_bound hF) (F.annihilates hF Q.v.val) hQ.residual i

theorem binary_size (hF : F.Valid Δ) (hR : IsTable F.B R) (hQ : Q.Valid) :
    (F.binary R Q).size ≤ I.m - I.n + I.m * max 1 (2 * I.n * Δ) + Δ :=
  replicate_size (K := F.box R Q) (w := width Q.lower Q.upper) (hR.1.trans_le hF.det_le)
    fun j ↦ Int.toNat_le.mpr (hQ.width j)

end Bounds

/-- Time parameter for applying the weighted solver, before cost compression. -/
theorem binaryTime {Ω : Type*} {N : Ω → ℕ} {Δ : ℕ} {I : Ω → Instance}
    {F : ∀ i, Data (I i)} {R : ∀ i, Labelling.{0} (I i).n} {Q : ∀ i, Window.Query (I i) Δ}
    (hm : Time N (fun i ↦ (I i).m)) (hn : Time N (fun i ↦ (I i).n))
    (hF : ∀ i, (F i).Valid Δ) (hR : ∀ i, IsTable (F i).B (R i)) (hQ : ∀ i, (Q i).Valid) :
    Time N (fun i ↦ ((F i).binary (R i) (Q i)).size +
      (nonobjective ((F i).binary (R i) (Q i))).width) := by
  have hr := (hm.mul (.const (2 * Δ))).mul (hn.mul (.const Δ))
  exact replicateTime (J := fun i ↦ (F i).box (R i) (Q i))
    (w := fun i ↦ width (Q i).lower (Q i).upper)
    (W := fun i ↦ 2 * (I i).n * Δ) (g := fun _ ↦ Δ)
    (Δ := fun _ ↦ 2 * Δ) (r := fun i ↦ (I i).m * (2 * Δ) * ((I i).n * Δ))
    (hm.mono fun i ↦ Nat.sub_le _ _) hm (((Small.const 2).mul hn).mul (.const Δ))
    (.const Δ) (.const (2 * Δ).size) (hr.mono fun _ ↦ Nat.size_le_self _)
    (fun i j ↦ Int.toNat_le.mpr ((hQ i).width j)) (fun i ↦ (hR i).1.trans_le (hF i).det_le)
    (fun i ↦ (F i).entry_bound (hF i)) (fun i ↦ (F i).demand_bound (hF i) (hQ i))

end GroupOptimization.GeneralDeltaIP.Pivot.Data
