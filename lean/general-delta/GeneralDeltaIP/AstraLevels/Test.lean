import GeneralDeltaIP.AstraLevels.Kernel
import GeneralDeltaIP.AstraLevels.Rows
import GeneralDeltaIP.ClassReduction.Frame

/-! # Claim 18.A. Verify the binary copy test in both polarities. -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Astra.Levels

open Matrix Polyhedra IP GroupConstrainedIP GroupSFM GroupSFM.Machine
open scoped Classical

open Finset Module Function Binary Systems Paper.S7 Terrain Gain
open Terminals (Frame)
open Shore

variable {n k m r q D L h B P : ℕ} {F : Terminals.Frame n} {T : Mat ℤ k n}
    {W : Mat ℤ r n} {π : Fin m → Fin n} {σ τ : Fin m → ℤ}

def Rounds (r D L : ℕ) (ε : ℝ) : Prop :=
  ∀ {N h : ℕ} (T : Matrix (Fin h) (Fin N) ℤ) (W : Matrix (Fin r) (Fin N) ℤ),
    MaxMinors (fromRows T W) D → ∀ H P : Finset (Fin N), P ⊆ H →
    Cap.rho (Cap.rowSpace (restrictCols (H \ P) T)) ≤ 1 →
    ∀ (x : Fin N → ℝ) (p : Fin r → ℤ), On H x →
    (∀ i, 0 ≤ x i ∧ x i ≤ ε) → (∑ i ∈ P, x i) ≤ ε →
    realMatrix T *ᵥ x = 0 → realMatrix W *ᵥ x = (L : ℝ) • realGain p →
    ∃ z : Fin N → ℤ, On (H \ P) z ∧ (∀ i, z i = 0 ∨ z i = 1) ∧
      T *ᵥ z = 0 ∧ W *ᵥ z = (L : ℤ) • p

variable {δ ε : ℝ}

theorem test (d : 0 < D) (hr : 0 < r) (hF : Coupled F) (ind : Independent F)
    (pack : F.packing q) (pol : Bool) (row : Cap.rowSpace T = dual (polar pol F.space))
    (cap : MaxMinors (fromRows T W) D) (pin : PinBound r q P) (solve : Rounds r D L ε)
    (dh : 0 ≤ δ) (le : δ ≤ ε) (small : δ ≤ 1 / (sectionFactor r D r q : ℝ))
    (fac : (sectionFactor r D r q : ℝ) * δ ≤ ε) (mass : (P : ℝ) * δ ≤ ε) :
    CopyTest T W δ L := by
  intro m π surj τ sign U V σ flip J one lim x p onJ box ker gain
  have b : MaxMinors (fromRows (signedCols U σ) (signedCols V σ)) D := by
    have eq : fromRows (signedCols U σ) (signedCols V σ) =
        SignedCopies.orient (SignedCopies.orient ((fromRows T W).submatrix id π) τ) σ := by
      ext (i | i) j <;> rfl
    rw [eq]
    exact ((cap.copies surj).reorient sign).reorient flip
  have mult : realGain ((L : ℤ) • p) = (L : ℝ) • realGain p := by
    ext; simp [realGain]
  cases pol
  · obtain ⟨H,inJ,y,onH,⟨bd,eq,reading⟩,tu⟩ :=
      rows d hr hF ind pack row sign flip J one lim _ b x ((L : ℤ) • p)
        dh small fac onJ ⟨box,ker,gain.trans mult.symm⟩
    obtain ⟨z,supp,binary,tz,wz⟩ := solve _ _ b H ∅ (empty_subset _)
      (by rw [sdiff_empty]; exact tu) y p onH bd (by simpa using dh.trans le)
        eq (reading.trans mult)
    exact ⟨z,fun j hj ↦ supp j (fun u ↦ hj (inJ (mem_sdiff.mp u).1)),binary,tz,wz⟩
  rcases J.eq_empty_or_nonempty with rfl | ne
  · have hx : x = 0 := funext fun i ↦ onJ i (notMem_empty i)
    refine ⟨0,fun _ _ ↦ rfl,fun _ ↦ .inl rfl,mulVec_zero _,?_⟩
    rw [hx,mulVec_zero,← mult] at gain
    rw [mulVec_zero]
    simpa [realGain,funext_iff] using gain
  simp only [polar,ite_true,dual_dual] at row
  obtain ⟨K,inJ,size,tu⟩ := pinsOnCopies pin hF pack row sign flip J ne one lim
  have sum : ∑ i ∈ K, x i ≤ ε := calc
    _ ≤ ∑ _i ∈ K, δ := sum_le_sum fun i _ ↦ (box i).2
    _ = (K.card : ℝ) * δ := by rw [sum_const,nsmul_eq_mul]
    _ ≤ (P : ℝ) * δ := mul_le_mul_of_nonneg_right (by exact_mod_cast size) dh
    _ ≤ ε := mass
  obtain ⟨z,supp,binary,tz,wz⟩ := solve _ _ b J K inJ tu x p onJ
      (fun i ↦ ⟨(box i).1,(box i).2.trans le⟩) sum ker gain
  exact ⟨z,fun j hj ↦ supp j (fun u ↦ hj (mem_sdiff.mp u).1),binary,tz,wz⟩

end GroupOptimization.GeneralDeltaIP.Astra.Levels
