import GeneralDeltaChallenges.Paper7Packing
import GeneralDeltaIP.PortTree.Assembly
import GeneralDeltaIP.PositiveCircuit.Results
import GeneralDeltaIP.PinSystem.Results

/-! # Lemma 7.4, dropping dependent rows and passing to minimal supports -/

namespace GroupOptimization.GeneralDeltaIP.Paper.S7

open Matrix Finset Gain
open private cast_kernel from GeneralDeltaIP.ThinTransport.Results

private theorem circuit_iff {N h k : ℕ} {T : Matrix (Fin h) (Fin N) ℤ}
    {A : Matrix (Fin k) (Fin N) ℤ} (tu : A.IsTotallyUnimodular)
    (full : LinearIndependent ℚ (overQ A).row) (rows : Cap.rowSpace A = Cap.rowSpace T)
    (x : Fin N → ℤ) : Circuit T x ↔ PositiveCircuit A univ x := by
  constructor
  · rintro ⟨bin, ⟨y, nonneg, nz, ker, supp⟩, minimal⟩
    obtain ⟨z, bz, kz, zn, sub⟩ :=
      positive_subword tu full y nonneg nz (real_kernel_mono rows.le ker)
    have pos (i) : 0 ≤ realGain z i := by
      rcases bz i with e | e <;> simp [realGain, e]
    have ne : realGain z ≠ 0 := by simpa [realGain,funext_iff] using zn
    have zeros (i) (hi : x i = 0) : z i = 0 := sub i ((supp i).mpr hi)
    have eq : z = x := by
      have minz := minimal _ pos ne (real_kernel_mono rows.ge (cast_kernel.mpr kz))
        (fun i hi => by simp [realGain, zeros i hi])
      funext i
      rcases bz i with e | e
      · exact e.trans (minz i (by simp [realGain, e])).symm
      · exact e.trans ((bin i).resolve_left (fun h => zero_ne_one ((zeros i h).symm.trans e))).symm
    rw [eq] at kz zn
    refine ⟨⟨fun i h => False.elim (h (mem_univ _)), bin, kz, zn⟩, ?_⟩
    exact fun y hp hn hk => minimal y hp hn (real_kernel_mono rows.ge hk)
  · rintro ⟨⟨_, bin, ker, nonzero⟩, min⟩
    refine ⟨bin, ⟨realGain x, ?_, ?_, real_kernel_mono rows.ge (cast_kernel.mpr ker), ?_⟩, ?_⟩
    · intro i
      rcases bin i with e | e <;> simp [realGain, e]
    · simpa [realGain,funext_iff] using nonzero
    · intro i
      simp [realGain]
    · exact fun y hp hn hk => min y hp hn (real_kernel_mono rows.le hk)

theorem circuitPacking : CircuitPacking := by
  intro K
  obtain ⟨P, hp, pack⟩ := positivePacking K
  refine ⟨P, hp, ?_⟩
  intro N h T tu
  obtain ⟨s, f, full, span⟩ := Cap.exists_presentation_submatrix T
  let A := T.submatrix f id
  have tua : A.IsTotallyUnimodular := tu.submatrix f id
  have eq := circuit_iff tua full span
  refine ⟨fun x hx => cast_kernel.mp (real_kernel_mono span.ge
    (cast_kernel.mpr ((eq x).mp hx).1.2.2.1)), ?_⟩
  intro limit
  have bound : PackLimit A univ K := by
    intro m x hx load
    choose y hy hle using fun i => positive_subcircuit tua full (hx i)
    apply limit m y (fun i => (eq _).mpr (hy i))
    exact fun j => (sum_le_sum fun i _ => hle i j).trans (load j)
  intro ι _ x w hx
  exact pack A univ tua full bound x w (fun i => (eq _).mp (hx i))

end GroupOptimization.GeneralDeltaIP.Paper.S7
