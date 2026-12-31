import GeneralDeltaChallenges.Devices

/-!
# A signed binary coordinate as an arm

The one-row matrix enforces balance of the three trace entries. Pin
the last entry to zero and take the first or second as the binary
coordinate according to the sign. If the coordinate is unavailable,
pin it to zero too. All three coordinates are read directly.
-/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Packing

open Matrix Finset Gain

namespace BitArm

private def row : Matrix (Fin 1) (Fin 3) ℤ := Matrix.of fun _ _ ↦ 1

private theorem tu : row.IsTotallyUnimodular := by
  intro k f g hf _
  have size : k ≤ 1 := by simpa using Fintype.card_le_of_injective f hf
  interval_cases k
  · exact ⟨1, by simp [det_fin_zero]⟩
  · exact ⟨1, by simp [row]⟩

private theorem full : LinearIndependent ℚ (overQ row).row := by
  apply linearIndependent_unique_iff.mpr
  intro eq
  have bad : ((1 : ℤ) : ℚ) = 0 := congrFun eq 0
  norm_num at bad

private theorem kernel (u : Transfer) : row *ᵥ u = 0 ↔ u 0 + u 1 + u 2 = 0 := by
  simp [funext_iff, row, mulVec, dotProduct, Fin.sum_univ_three]

private def index (s : ℤ) : Fin 3 := if s = 1 then 0 else 1

private theorem read_index {s : ℤ} (hs : |s| = 1) (x : ℤ) :
    ![s*x, -(s*x), 0] (index s) = x := by
  rcases (abs_eq zero_le_one).mp hs with rfl | rfl <;> norm_num [index]

private theorem recover {s : ℤ} (hs : |s| = 1) (u : Transfer)
    (ker : row *ᵥ u = 0) (pin : u 2 = 0) :
    u = ![s * u (index s), -(s * u (index s)), 0] := by
  rw [kernel] at ker
  funext i
  rcases (abs_eq zero_le_one).mp hs with rfl | rfl <;>
    fin_cases i <;> norm_num [index] <;> omega

end BitArm

open BitArm

theorem bitArm {G : Type} [AddCommGroup G] (s : ℤ) (hs : |s| = 1)
    (label : ℤ →+ G) (value : ℤ →+ ℤ) (live : Prop) :
    ∃ A : Arm G, A.Quiet ∧ ∀ (t : Transfer) (a : G) (v : ℤ), A.Attains t a v ↔
      ∃ x : ℤ, (x = 0 ∨ x = 1) ∧ (x ≠ 0 → live) ∧ t = ![s*x, -(s*x), 0] ∧
        a = label x ∧ v = value x := by
  classical
  let pins : Finset (Fin 3) := univ.filter fun i ↦ i = 2 ∨ (i = index s ∧ ¬ live)
  let read := Pi.evalAddMonoidHom (fun _ : Fin 3 ↦ ℤ) (index s)
  let A : Arm G := ⟨3, 1, BitArm.row, tu, full, {index s}, pins, id,
    fun u ↦ (kernel u).mp, label.comp read, value.comp read⟩
  refine ⟨A, ?_, ?_⟩
  · intro u _ zero
    have eq : u = 0 := zero
    rw [eq, map_zero]
  intro t a v
  constructor
  · rintro ⟨u, lift, rfl, rfl, rfl⟩
    have pin : u 2 = 0 := lift.pins _ (by change 2 ∈ pins; simp [pins])
    refine ⟨u (index s), lift.bits _ (mem_singleton_self _), ?_,
      recover hs u lift.ker pin, rfl, rfl⟩
    intro nz
    by_contra no
    exact nz (lift.pins _ (by change index s ∈ pins; simp [pins, no]))
  · rintro ⟨x, bits, active, rfl, rfl, rfl⟩
    let u : Transfer := ![s*x, -(s*x), 0]
    have readout : u (index s) = x := read_index hs x
    refine ⟨u, ⟨(kernel u).mpr (by simp [u]), ?_, ?_⟩, rfl,
      congrArg label readout, congrArg value readout⟩
    · intro i hi
      obtain rfl : i = index s := mem_singleton.mp hi
      rwa [readout]
    · intro i hi
      change i ∈ pins at hi
      rcases (mem_filter.mp hi).2 with rfl | ⟨rfl, no⟩
      · rfl
      · exact readout.trans (by_contra fun nz ↦ no (active nz))

end GroupOptimization.GeneralDeltaIP.Packing
