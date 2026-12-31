import GeneralDeltaChallenges.ActualSearch

/-! # Uniform signed lift for any list of rational relations -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Actual

open Finset Matrix Module Binary Function Cap Saturation
open Gain.Reading
open scoped Classical

open GroupSFM GroupSFM.Machine GroupConstrainedIP IP StarRepair Subdivision

variable {N m p r b D k d : ℕ}
    {H : Matrix (Fin r) (Fin N) ℤ} {a z : Fin N → Fin m}
    {A : Matrix (Fin N) (Fin m) ℤ} {B : Fin b → Fractions N}

def listData (B : Fin b → Fractions N) := Value.vec b fun j ↦ .fractions (B j)

def listed (B : Fin b → Fractions N) := Set.range fun j ↦ (B j).val

def problem (H : Matrix (Fin r) (Fin N) ℤ) (a z : Fin N → Fin m)
    (B : Fin b → Fractions N) := Value.pair (StarCode.pack H a z) (listData B)

/-- The matrix is returned in vertex-by-label order, including the empty case. -/
def result (s : Fin p → Fin m) (Y : Matrix (Fin N) (Fin p) ℤ) :=
  Value.pair (Path.labels s) (.integerMatrix Yᵀ)

def correct (D k d : ℕ) (H : Matrix (Fin r) (Fin N) ℤ) (a z : Fin N → Fin m)
    (B : Fin b → Fractions N) (out : Value) :=
  let t := ForestLift.editBound D k
  let q := defectBound D k + d*t
  ∃ (p : ℕ) (s : Fin p → Fin m) (Y : Matrix (Fin N) (Fin p) ℤ),
    out = result s Y ∧ Injective s ∧ Exact a z s Y ∧
      Solution (Cap.rowSpace H) (listed B) Y (t + q) q

def allowed (d : ℕ) (H : Matrix (Fin r) (Fin N) ℤ) (a z : Fin N → Fin m)
    (B : Fin b → Fractions N) :=
  ∀ w ∈ listed B, w ∈ dual (Cap.rowSpace H) ∧ (touches a z w).card ≤ d

def FilterList : Prop :=
  ∀ {Ω : Type} {E : Env Ω} {N m b : Ω → ℕ}
    {A : ∀ i, Matrix (Fin (N i)) (Fin (m i)) ℤ}
    {B : ∀ i, Fin (b i) → Fractions (N i)},
    SP E (fun i ↦ raw (A i)) → SP E (fun i ↦ listData (B i)) →
    (∀ i e, Simple (A i e)) →
    ∃ (p : Ω → ℕ) (s : ∀ i, Fin (p i) → Fin (m i)),
      (∀ i, Retains (A i) (keep (A i) (listed (B i))) (s i)) ∧
      SP E (fun i ↦ result (s i) ((A i).submatrix id (s i)))

def FinishList : Prop :=
  ∀ {N m p r b D k d : ℕ} (H : Matrix (Fin r) (Fin N) ℤ)
    (a z : Fin N → Fin m) (B : Fin b → Fractions N) (A : Matrix (Fin N) (Fin m) ℤ),
    allowed d H a z B → Preliminary D k (Cap.rowSpace H) a z A →
    ∀ s : Fin p → Fin m, Retains A (keep A (listed B)) s →
    correct D k d H a z B (result s (A.submatrix id s))

def LiftProgram : Prop :=
  ∀ (D k d : ℕ), ∃ (q : ICode) (f g : ℕ),
    ∀ {N m r b : ℕ} (H : Matrix (Fin r) (Fin N) ℤ)
      (a z : Fin N → Fin m) (B : Fin b → Fractions N),
      LinearIndependent ℚ (overQ H).row → rho (Cap.rowSpace H) ≤ D →
      distance (modTwo (Cap.rowSpace H)) (tension (ZMod 2) a z) ≤ k → allowed d H a z B →
      Runs q f g (N + m + r + b) (problem H a z B) (correct D k d H a z B)

end GroupOptimization.GeneralDeltaIP.Actual
