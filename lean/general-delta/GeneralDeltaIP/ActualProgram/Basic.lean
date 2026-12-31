import GeneralDeltaChallenges.ActualProgram
import GeneralDeltaIP.Program.Basic

/-! # Signed lift inputs and their size measure -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Actual

open Finset Matrix Module Binary Function Cap Saturation
open Gain.Reading
open scoped Classical

open GroupSFM GroupSFM.Machine GroupConstrainedIP Certificates TrimodularIP.Program
open IP StarRepair Subdivision

structure Input (D k d : ℕ) where
  N : ℕ
  m : ℕ
  r : ℕ
  b : ℕ
  H : Matrix (Fin r) (Fin N) ℤ
  a : Fin N → Fin m
  z : Fin N → Fin m
  B : Fin b → Fractions N
  full : LinearIndependent ℚ (overQ H).row
  cap : rho (Cap.rowSpace H) ≤ D
  close : distance (modTwo (Cap.rowSpace H)) (tension (ZMod 2) a z) ≤ k
  support : allowed d H a z B

variable {D k d : ℕ}

def Input.size (I : Input D k d) := I.N + I.m + I.r + I.b
def Input.src (I : Input D k d) := problem I.H I.a I.z I.B
def Input.accept (I : Input D k d) := correct D k d I.H I.a I.z I.B

theorem labelWords {Ω : Type} {L N m : Ω → ℕ} (a : ∀ i, Fin (N i) → Fin (m i))
    (n : Time L N) (v : Time L m) :
    Time L (fun i ↦ (Path.labels (a i)).words) := by
  simp only [Path.labels,Value.words]
  refine (((n.mul v).add n).add (.const 1)).mono fun i ↦ ?_
  apply Nat.add_le_add_right
  apply Nat.add_le_add_right
  calc
    _ ≤ ∑ _e : Fin (N i), m i := Finset.sum_le_sum fun e _ ↦ (a i e).isLt
    _ = _ := by simp

theorem Input.words :
    Time (@Input.size D k d) (fun I ↦ I.src.words) := by
  have n : Time (@Input.size D k d) Input.N :=
    Small.base.mono fun i ↦ by unfold Input.size; omega
  have v : Time (@Input.size D k d) Input.m :=
    Small.base.mono fun i ↦ by unfold Input.size; omega
  have r : Time (@Input.size D k d) Input.r :=
    Small.base.mono fun i ↦ by unfold Input.size; omega
  have b : Time (@Input.size D k d) Input.b :=
    Small.base.mono fun i ↦ by unfold Input.size; omega
  have row := (n.add n).add (.const 1)
  have matrix := ((r.mul row).add r).add (.const 1)
  have pair := ((labelWords Input.a n v).add (labelWords Input.z n v)).add (.const 1)
  have data := ((v.add (.const 1)).add ((matrix.add pair).add (.const 1))).add (.const 1)
  have relations := ((b.mul ((row.add row).add (.const 1))).add b).add (.const 1)
  simp only [Input.src,problem,StarCode.pack,listData,Value.integerMatrix,Value.fractions,
    Value.words,Value.integerVector,Value.rats_words,Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,smul_eq_mul]
  exact (data.add relations).add (.const 1)

end GroupOptimization.GeneralDeltaIP.Actual
