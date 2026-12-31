import GeneralDeltaChallenges.RegularCompress
import GeneralDeltaChallenges.RegularMin

/-! # Consistency and error of one compression -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.RecoverRegular

open Finset Matrix Module Function
open GroupSFM GroupSFM.Machine GroupConstrainedIP PathTest BinaryCode Binary
open scoped Classical

variable {n r p b k : ℕ} {A : Matrix (Fin r) (Fin n) (ZMod 2)}
    {U V W : Space n} {B C : Mat n} {S T : Finset (Fin n)}
variable {F : Box n p} {R : Space (Sᶜ.card + p)}

def RestoreInput : Prop :=
  ∀ {n p : ℕ} {U : Space n} {S : Finset (Fin n)} {F : Box n p},
    Ports U S F → expand U S F (U.map (send S F)) = U

def ExpandCost : Prop :=
  ∀ {n p : ℕ} {U : Space n} {S : Finset (Fin n)} {F : Box n p} (R : Space (Sᶜ.card+p)),
    Ports U S F → codimSum U (expand U S F R) ≤ codimSum (U.map (send S F)) R

def ForwardRegular : Prop :=
  ∀ {n p : ℕ} {U W : Space n} {S : Finset (Fin n)} {F : Box n p},
    Regular W → same U W S → least W S → Ports U S F →
    Regular (U.map (marking S (portsMap S F))) ∧ Regular (W.map (send S F)) ∧
      codimSum (U.map (send S F)) (W.map (send S F)) ≤ codimSum U W

def Shorter : Prop :=
  ∀ {n p : ℕ} {U : Space n} {S : Finset (Fin n)} {F : Box n p},
    small U S → Ports U S F → Sᶜ.card + p < n

end GroupOptimization.GeneralDeltaIP.RecoverRegular
