import GeneralDeltaChallenges.AstraBoxes
import GeneralDeltaChallenges.TerminalFrame

/-! # Theorem C and Lemma 18.1. Signed systems with arbitrary terminal lists. -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Astra.Systems

open Matrix Polyhedra IP GroupConstrainedIP GroupSFM GroupSFM.Machine
open scoped Classical

open Finset Module Function Binary DisplayTree Shore Terminals Circuits



/-- The partition may be padded with unused empty blocks. The lists in a
frame contain zero and the signed units. Balance on a vertex set means
consistency of the sign equations for *all* pairs in each block, including
parallel links from different blocks. -/
structure Coupled {n : ℕ} (F : Frame n) : Prop where
  partition : Shore.Partition F.S
  privateRows : ∀ r, ∃ i, ∀ j ∉ F.S i, F.M r j = 0
  tu : F.M.IsTotallyUnimodular
  exports : ∀ i z, Circuit (null F.M) z → (∀ j ∉ F.S i, z j = 0) →
    ∃ x ∈ F.terminals i, ∃ y ∈ F.terminals i, F.P *ᵥ z = x - y

def Independent {n : ℕ} (F : Frame n) :=
  LinearIndependent ℚ ((overQ F.P).fromRows (overQ F.M)).row

/-- The listed basis is the optimization input. The solver can ignore the
redundant presentation of R. A false polarity selects the row space. -/
def SignedBox : Prop :=
  ∀ D g h q : ℕ, 1 ≤ D → 1 ≤ g →
    ∃ (alg : ICode) (d b : ℕ), ∀ (I : RawBox) (F : Frame I.n) (p : Bool),
      Coupled F → Independent F → F.packing q → I.equations = false →
      LinearIndependent ℚ (overQ I.B).row →
      I.space ≤ polar p F.space → finrank ℚ (polar p F.space) - finrank ℚ I.space ≤ h →
      Cap.rho (polar p F.space) ≤ D → Cap.rho I.space ≤ D → I.L.m ≤ g →
      Solves alg d b (I.n + I.m) I.input I.Correct

def MinorBound : Prop :=
  ∀ {n q : ℕ} (F : Frame n), Coupled F → F.packing q →
    Cap.rho F.space = Cap.rho (dual F.space) ∧ Cap.rho F.space ≤ 2^q

end GroupOptimization.GeneralDeltaIP.Astra.Systems
