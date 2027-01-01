import GeneralDeltaChallenges.ShoreRefine
import GeneralDeltaChallenges.PathGraphic

/-! # Theorem 6.3, computing the actual signed coefficient graph

The masks identify the shores found by the two cut searches. Their
refinement into private components, the integral readers and all directed
edges are computed from the integral rows and masks. The graphic view
is a promise only. There is no distance allowance in the conclusion.
-/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Paper.S6.Arity

open Matrix Module Binary Saturation Replication PortMap DisplayTree Subdivision
open GroupSFM GroupSFM.Machine GroupConstrainedIP

variable {k v : ℕ} {p : Fin k → ℕ}

def channels (L : Rational k) (S : Shore.Family k) (D : Boards (Shore.Domain S) p) :=
  code ℚ D (Shore.ports k) (copies L (Shore.physical S))

structure Articulation (L : Rational k) (P S : Shore.Family k)
    (D : Boards (Shore.Domain S) p) (a z : Fin (k*3) → Fin (v+1)) : Prop where
  refinement : Shore.Refinement L P S
  partition : Shore.Partition S
  valid : Shore.Correct L S D
  size : ∀ i, p i ≤ (S i).card
  graph : channels L S D = tension ℚ a z
  dimension : finrank ℚ (channels L S D) = v

def Articulate : Prop :=
  ∀ {Ω : Type} {src : Ω → Value} {k r : Ω → ℕ} {P : ∀ i, Shore.Family (k i)}
    {H : ∀ i, Matrix (Fin (r i)) (Fin (k i)) ℤ},
    BitData src (fun i ↦ RecoverRegular.capSource (H i)) →
    BitData src (fun i ↦ Shore.masks (P i)) →
    (∀ i, let L := Cap.rowSpace (H i)
          Cap.rho L ≤ 1 ∧ Shore.Partition (P i) ∧ Shore.Promising L (P i) ∧
            Shore.graphic L (modTwo L) (P i)) →
    ∃ (S : ∀ i, Shore.Family (k i)) (p : ∀ i, Fin (k i) → ℕ)
      (D : ∀ i, Boards (Shore.Domain (S i)) (p i)) (v : Ω → ℕ)
      (a z : ∀ i, Fin (k i * 3) → Fin (v i + 1)),
      BitData src (fun i ↦ .pair (Shore.masks (S i))
        (.pair (Shore.blocks (S i) (D i)) (PathTest.graph (a i) (z i)))) ∧
      ∀ i, Articulation (Cap.rowSpace (H i)) (P i) (S i) (D i) (a i) (z i)

end GroupOptimization.GeneralDeltaIP.Paper.S6.Arity
