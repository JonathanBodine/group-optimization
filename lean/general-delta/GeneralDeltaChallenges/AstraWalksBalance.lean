import GeneralDeltaChallenges.AstraWalksWidth
import GeneralDeltaChallenges.BitPrograms

/-! # Size and time guarantees for editing a signed graph -/

noncomputable section
namespace GroupOptimization.GeneralDeltaIP.AstraWalks.Trails
open GeneralDeltaIP.Flow Finset
open scoped Classical

variable {V I U E : Type} {f : I → Dart V} {g : E → Dart U} {a b q : ℕ}


open GroupSFM.Machine

structure Job where
  n : ℕ
  m : ℕ
  graph : Fin m → Dart (Fin n)

def stateCode {n : ℕ} (x : State (Fin n)) : Value := .pair (.idx x.1.val) (.bit x.2)

def Job.data (J : Job) : Value :=
  .pair (.idx J.n) (.vec J.m fun i ↦ .pair (stateCode (J.graph i).tail) (stateCode (J.graph i).head))

def Job.src (J : Job) : Value := .pair (.pair (.idx 1) (.rat 1)) J.data

def unsatisfied [Fintype I] (f : I → Dart V) (σ : V → Bool) :=
  univ.filter fun e ↦ recolor σ (f e).tail ≠ recolor σ (f e).head

def Job.reply (J : Job) (σ : Fin J.n → Bool) :=
  Value.pair (.mask (unsatisfied J.graph σ)) (.vec J.n fun i ↦ .bit (σ i))

def balanceCost (k : ℕ) := 8*k+64*k^2

/-- The same program works for all k. The switch and the deleted edges
are output explicitly. The optimal deletion set is not given. -/
def PolynomialBalance : Prop :=
  ∃ σ : ∀ J : Job, Fin J.n → Bool, BitData Job.src (fun J ↦ J.reply (σ J)) ∧
    ∀ J, Direct J.graph (σ J) (univ \ unsatisfied J.graph (σ J)) ∧
    ∀ k (X : Finset (Fin J.m)), X.card ≤ k → (∃ η, Direct J.graph η (univ \ X)) →
      (unsatisfied J.graph (σ J)).card ≤ balanceCost k

end GroupOptimization.GeneralDeltaIP.AstraWalks.Trails
