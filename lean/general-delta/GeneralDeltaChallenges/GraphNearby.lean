import GeneralDeltaChallenges.GraphEndpoints
import GeneralDeltaChallenges.ActualProgram

/-! # Turning a nearby binary graph into an IP comparison -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.GraphGuide

open Finset Matrix Module Binary Function Cap Saturation
open Gain.Reading Actual Subdivision StarRepair
open scoped Classical

open GroupSFM GroupSFM.Machine GroupConstrainedIP

variable {N m n p r D k : ℕ} {A : Matrix (Fin m) (Fin n) ℤ} {I : Instance}

def close (I : Instance) (a z : Fin I.m → Fin p) (k : ℕ) :=
  distance (modTwo (readings ℚ I.A)) (tension (ZMod 2) a z) ≤ k

def limit (D k : ℕ) := ForestLift.editBound D k + defectBound D k

def target (D k : ℕ) (I : Instance) :=
  nearMatrix (2 ^ defectBound D k) (limit D k) I.m I.kernel

def ToGuide : Prop :=
  ∀ {D k p h : ℕ} (I : Instance) (a z : Fin I.m → Fin p)
    (A : Matrix (Fin I.m) (Fin p) ℤ),
    Preliminary D k (readings ℚ I.A) a z A →
    ∀ s : Fin h → Fin p, Retains A (keep A ∅) s →
    target D k I (raw (A.submatrix id s))

def ToGuideCode : Prop :=
  ∀ (D k : ℕ) {Ω : Type} {E : Env Ω} {I : Ω → Instance}
    {p : Ω → ℕ} [∀ i, Nonempty (Fin (p i))] {a z : ∀ i, Fin (I i).m → Fin (p i)},
    SP E (fun i ↦ (I i).input) → SP E (fun i ↦ .idx (p i)) →
    SP E (fun i ↦ Path.labels (a i)) → SP E (fun i ↦ Path.labels (z i)) →
    (∀ i, (I i).Promised D) → (∀ i, close (I i) (a i) (z i) k) →
    ∃ out, SP E out ∧ ∀ i, target D k (I i) (out i)

def WithGraph : Prop :=
  ∀ D k, 0 < D → ∃ (q : ICode) (d e : ℕ), ∀ (I : Instance) {p : ℕ}
    (a z : Fin I.m → Fin p), I.Promised D → close I a z k →
    Solves q d e (I.m + I.n + p)
      (.pair I.input (.pair (.idx p) (.pair (Path.labels a) (Path.labels z)))) I.Correct

end GroupOptimization.GeneralDeltaIP.GraphGuide
