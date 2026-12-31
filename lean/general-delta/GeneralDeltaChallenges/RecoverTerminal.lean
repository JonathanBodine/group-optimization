import GeneralDeltaChallenges.RecoverRegular

/-! # Graphic and cographic terminal comparisons -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.RecoverRegular

open Finset Matrix Module Function
open GroupSFM GroupSFM.Machine GroupConstrainedIP PathTest BinaryCode Binary
open scoped Classical

variable {n r p b k : ℕ} {A : Matrix (Fin r) (Fin n) (ZMod 2)}
    {U V W : Space n} {B C : Mat n} {S T : Finset (Fin n)}

def incidence (a c : Fin n → Fin p) : Matrix (Fin p) (Fin n) (ZMod 2) :=
  Matrix.of fun v j ↦ (if c j = v then 1 else 0) - (if a j = v then 1 else 0)

def either (U : Space n) (b : ℕ) :=
  n ≤ 10 ∨ RecoverGraph.near U b ∨ RecoverGraph.near (dual U) b

def shortcut (U : Space n) (b : ℕ) (y : Value) :=
  (¬ either U b ∧ y = noResult) ∨
    ∃ B, close U (max (RecoverGraph.limit b) 10) B ∧ y = withResult (matrix B)

def Incidence : Prop :=
  ∀ {n p : ℕ} (a c : Fin n → Fin p),
    space (incidence a c) = Subdivision.tension (ZMod 2) a c ∧ Regular (space (incidence a c))

def IncidenceCode : Prop :=
  ∀ {Ω : Type} {E : Env Ω} {n p : Ω → ℕ} {a c : ∀ i, Fin (n i) → Fin (p i)},
    SP E (fun i ↦ graph (a i) (c i)) → SP E (fun i ↦ matrix (incidence (a i) (c i)))

def DualCost : Prop :=
  ∀ {ι : Type} [Fintype ι] (U W : Submodule (ZMod 2) (ι → ZMod 2)),
    codimSum (dual U) (dual W) = codimSum U W

def Terminal : Prop :=
  ∀ b, ∃ (q : ICode) (d e : ℕ), ∀ {r n : ℕ} (A : Matrix (Fin r) (Fin n) (ZMod 2)),
    Runs q d e (r+n) (SignTable.source A) (shortcut (space A) b)

end GroupOptimization.GeneralDeltaIP.RecoverRegular
