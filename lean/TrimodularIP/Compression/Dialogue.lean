import TrimodularIP.Compression.Service
import TrimodularIP.Compression.Allowance
import TrimodularIP.Timing.CompressionInput

/-!
# Exact, timed homogeneous sign compression, including ties
-/

noncomputable section

namespace GroupOptimization.TrimodularIP.PriceReduction

open OAI.Optimization.LinearProgramming OracleSpec GroupSFM GroupSFM.Machine
open scoped Classical



open Lattice Matrix SignType

variable {n M : ℕ}

def rounded (w : Fin n → ℤ) (M : ℕ) :=
  SignQueries.run (fun x ↦ decide (0 ≤ signOf w x)) (lllRoundingProgram n M)

/-- The actual dialogue (including all packet transfers) applied to
the sign comparison service on the given integer price vector. -/
theorem completes (w : Fin n → ℤ) (hn : 0 < n) (hM : 0 < M) :
    machine.ComputesWithin (fun _ ↦ ask w) (input n M) (allowance n M)
      (fun _ x ↦ x = signRowWord (rounded w M)) := by
  obtain ⟨c,hc,hs⟩ := Lattice.Bit.Driver.rounding_session_on_history hn hM
    (realCoordinates w) (signOf w) (fun _ ↦ rfl) (fun _ ↦ ask w)
    (fun _ a _ ↦ ask_wire w a) []
  obtain ⟨t,r,hr,ht,he,_,hout⟩ := WordDialogue.machine_computes procedure _ hs
  refine ⟨t,r,hr,ht.trans ?_,he,hout⟩
  exact Nat.add_le_add (Nat.mul_le_mul_right _ (Nat.succ_le_succ hc)) le_rfl

theorem rounded_spec (w : Fin n → ℤ) (hn : 0 < n) (hM : 0 < M) :
    (∀ j, ((rounded w M) j).natAbs < 2 ^ (radixWidth n M * n)) ∧
    Short.Preserves w (rounded w M) M := by
  have h := lllRoundingProgram_correct hn hM (realCoordinates w) (signOf w) (fun _ ↦ rfl)
  refine ⟨fun j ↦ Nat.size_le.mp (h.2.2.1 j),fun x hx ↦ ?_⟩
  have e : sign (x ⬝ᵥ rounded w M) = sign (realCoordinates x ⬝ᵥ realCoordinates w) :=
    h.2.2.2 x hx.le
  rw [real_value] at e
  rw [dotProduct_comm,dotProduct_comm w,← sign_nonneg_iff,e,sign_nonneg_iff]
  exact_mod_cast Iff.rfl

variable {Ω : Type} {E : Env Ω} {n M : Ω → ℕ} {w : ∀ i, Fin (n i) → ℤ}

theorem roundCode (hw : SP E (fun i ↦ .integerVector (w i)))
    (hm : SP E (fun i ↦ .idx (M i))) (hn : ∀ i, 0 < n i) (hp : ∀ i, 0 < M i) :
    SP E (fun i ↦ .integerVector (rounded (w i) (M i))) := by
  have h := simulate (allowanceCode hw.len hm) (inputCode hw.len hm)
    (fun i ↦ askSize (w i)) (service hw) (fun i ↦ completes (w i) (hn i) (hp i))
  exact (readCode hw.len h).congr fun i ↦ by rw [read_recovers]

end GroupOptimization.TrimodularIP.PriceReduction
