import TrimodularIP.Compression.Decode
import TrimodularIP.Compression.Input

/-!
# Implementing the sign oracle by an exact scalar product
-/

noncomputable section

namespace GroupOptimization.TrimodularIP.PriceReduction

open OAI.Optimization.LinearProgramming OracleSpec GroupSFM GroupSFM.Machine
open scoped Classical



open Lattice Polyhedra Matrix SignType
variable {n : ℕ}

def comparison (x w : Fin n → ℤ) : ℚ := intVec ℚ x ⬝ᵥ intVec ℚ w

def ask (w : Fin n → ℤ) (p : Word) : Word :=
  let v := comparison (read n p) w
  if v < 0 then signReply .lt else if 0 < v then signReply .gt else signReply .eq

theorem askSize (w : Fin n → ℤ) (p : Word) : (ask w p).length ≤ 2 := by
  simp [ask,apply_ite List.length]

theorem compare_value (x w : Fin n → ℤ) :
    comparison x w = ((x ⬝ᵥ w : ℤ) : ℚ) := by
  simp [comparison,intVec,dotProduct]

theorem real_value (x w : Fin n → ℤ) :
    realCoordinates x ⬝ᵥ realCoordinates w = ((x ⬝ᵥ w : ℤ) : ℝ) := by
  simp [realCoordinates,dotProduct]

def signOf (w : Fin n → ℤ) (x : Fin n → ℤ) :=
  sign (realCoordinates x ⬝ᵥ realCoordinates w)

theorem ask_wire (w x : Fin n → ℤ) :
    ask w (signRowWord x) = signReply (orderOfSign (signOf w x)) := by
  simp only [ask,read_recovers,compare_value,signOf,real_value]
  rcases lt_trichotomy (x ⬝ᵥ w) 0 with h|h|h
  · have hn : ((x ⬝ᵥ w : ℤ) : ℝ) < 0 := by exact_mod_cast h
    rw [sign_neg hn,ite_eq_left (by exact_mod_cast h)]
    rfl
  · simp [h,orderOfSign]
  have hp : (0 : ℝ) < ↑(x ⬝ᵥ w : ℤ) := by exact_mod_cast h
  rw [sign_pos hp,ite_eq_right (by exact_mod_cast not_lt.mpr h.le),ite_eq_left (by exact_mod_cast h)]
  rfl

variable {Ω : Type} {E : Env Ω} {n : Ω → ℕ} {w : ∀ i, Fin (n i) → ℤ}

theorem service (hw : SP E (fun i ↦ .integerVector (w i))) :
    Service E (fun i ↦ ask (w i)) := by
  intro A D g l p h
  have hw' := hw.pull l
  have hh : SP D (fun i ↦ .rat (comparison (read (n (g i)) (p i)) (w (g i)))) :=
    (readCode hw'.len h).dot hw'
  have yes := (Run.zeroQ D).ltQ hh
  have no := hh.ltQ (.zeroQ D)
  refine (no.ite (constantCode D (signReply .lt)) (yes.ite
    (constantCode D (signReply .gt)) (constantCode D (signReply .eq)))).congr fun i ↦ ?_
  simp only [ask]
  split_ifs <;> rfl

end GroupOptimization.TrimodularIP.PriceReduction
