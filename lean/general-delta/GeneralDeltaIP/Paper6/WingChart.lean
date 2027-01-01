import GeneralDeltaChallenges.Paper6NetworkCode
import GeneralDeltaIP.Paper6.ChartLiftResults
import GeneralDeltaIP.ChartCode.Results
import GeneralDeltaIP.BitPrograms.Results

/-! # Choosing and ordering the at most two active channels

Only the matrix entries and the ordered sites are written. The
basis permutation certifies which columns are already normalized.
-/

noncomputable section

set_option autoImplicit false

namespace GroupOptimization.GeneralDeltaIP.Paper.S6.Arity.Local.Wing

open Matrix Function Polyhedra Binary PortMap PortMinor PortSign Charts
open GroupSFM GroupSFM.Machine GroupConstrainedIP
open PathTest (points)
open scoped Classical

variable {n p v : ℕ} {T : Mat ℤ p n} {a b : Fin n → ℤ} {I : Fin p → Fin n}
  {u w : Fin 3 → Fin (v+1)}

def payload {n d v : ℕ} (A : Mat ℤ d n) (s : Fin (d+1) → Fin (v+1)) :=
  Value.pair (.integerMatrix A) (points s)

def output (T : Mat ℤ p n) (I : Fin p → Fin n) (a b : Fin n → ℤ)
    (u w : Fin 3 → Fin (v+1)) : Value :=
  .pair (.integerMatrix (normT T I)) <|
    if a = 0 then payload (0 : Mat ℤ 0 n) (![u 0])
    else if b = 0 then payload (Matrix.of ![wipe T I a]) ![u 0,w 0]
    else if w 0 = u 1 then
      payload (Matrix.of ![wipe T I a,wipe T I b]) ![u 0,w 0,w 1]
    else payload (Matrix.of ![wipe T I b,wipe T I a]) ![u 1,w 1,w 0]

def exactAt (T : Mat ℤ p n) (a b : Fin n → ℤ) (u w : Fin 3 → Fin (v+1))
    (U : Wing v n) :=
  U.Valid ∧ ∀ (x : Fin (v+1) → ℚ) (y : Fin n → ℚ),
    U.realizes x y ↔ y - (diff u w x 0 • rval a + diff u w x 1 • rval b) ∈ Cap.rowSpace T

theorem greedy (tu : T.IsTotallyUnimodular) (full : LinearIndependent ℚ (overQ T).row) :
    IsUnit (T.submatrix id (Normal.cols full)).det :=
  unit_square tu _ (Normal.nonsingular full)

theorem inverse (tu : T.IsTotallyUnimodular) (full : LinearIndependent ℚ (overQ T).row) :
    (overQ (Normal.block full))⁻¹ * overQ T = overQ (normT T (Normal.cols full)) := by
  have factor : overQ (Normal.block full) * overQ (normT T (Normal.cols full)) = overQ T := by
    change rat (Normal.block full) * rat (normT T (Normal.cols full)) = rat T
    rw [rat,rat,← Matrix.map_mul,Normal.block,mul_norm (greedy tu full)]
  conv_lhs => rhs; rw [← factor]
  rw [← Matrix.mul_assoc,Matrix.nonsing_inv_mul _ (Normal.unit full),Matrix.one_mul]

variable {Ω : Type} {E : Env Ω} {N P V : Ω → ℕ} {A : ∀ i, Mat ℤ (P i) (N i)}
  {r s : ∀ i, Fin (N i) → ℤ} {J : ∀ i, Fin (P i) → Fin (N i)}
  {U W : ∀ i, Fin 3 → Fin (V i + 1)}

theorem chartCode (dim : SP E (fun i ↦ .idx (N i)))
    (data : SP E (fun i ↦ .integerMatrix (A i)))
    (tu : ∀ i, (A i).IsTotallyUnimodular)
    (full : ∀ i, LinearIndependent ℚ (overQ (A i)).row) :
    SP E (fun i ↦ .integerMatrix (normT (A i) (Normal.cols (full i)))) ∧
    SP E (fun i ↦ points (Normal.cols (full i))) := by
  have ha : SP E (fun i ↦ .mat (overQ (A i))) := data
  have tr := ha.transposed dim
  have order := tr.greedyOrder tr.len.empty (fun i ↦ Normal.rank (full i))
  have pivot : SP E (fun i ↦ .mat (overQ (Normal.block (full i)))) := ha.pickColumns order
  have inv := pivot.invertQ fun i ↦ (Normal.unit (full i)).ne_zero
  exact ⟨(inv.matrixMul ha dim).congr fun i ↦ congrArg Value.mat (inverse (tu i) (full i)),order⟩

end GroupOptimization.GeneralDeltaIP.Paper.S6.Arity.Local.Wing
