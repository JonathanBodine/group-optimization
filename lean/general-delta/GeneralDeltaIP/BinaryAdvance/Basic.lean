import GeneralDeltaChallenges.BinarySweep
import GeneralDeltaIP.BinaryProduct.Results
import GeneralDeltaIP.StarMachine.Step

/-! # The elementary bit operations used in elimination -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.BinaryCode

open Finset Matrix Module Function
open GroupSFM GroupSFM.Machine GroupConstrainedIP
open scoped Classical

variable {Ω : Type} {E : Env Ω} {r n m p : Ω → ℕ}
    {A : ∀ i, Matrix (Fin (r i)) (Fin (n i)) (ZMod 2)}
    {x y : ∀ i, Fin (n i) → ZMod 2}

theorem difference (a : SP E (fun i ↦ vector (x i))) (b : SP E (fun i ↦ vector (y i))) :
    SP E (fun i ↦ vector (x i - y i)) := by
  refine a.len.vec fun _ l j ↦ ?_
  have h := (a.pull l).get (i := fun u ↦ u.2) j
  have k := (b.pull l).get (i := fun u ↦ u.2) j
  exact ((h.conj k.neg).disj (h.neg.conj k)).iff fun i ↦
    (by decide : ∀ u v : ZMod 2, (u ≠ 0 ∧ ¬ v ≠ 0 ∨ ¬ u ≠ 0 ∧ v ≠ 0) ↔ u - v ≠ 0) _ _

theorem imageCode {u : ∀ i, Fin (r i) → ZMod 2}
    (a : SP E (fun i ↦ matrix (A i))) (size : SP E (fun i ↦ .idx (n i)))
    (v : SP E (fun i ↦ vector (u i))) :
    SP E (fun i ↦ vector (u i ᵥ* A i)) := by
  have t := transposeCode a size
  refine size.vec fun _ l j ↦ ?_
  exact dot (v.pull l) ((t.pull l).get (i := fun i ↦ i.2) j)

theorem supportCode (a : SP E (fun i ↦ vector (x i))) :
    SP E (fun i ↦ .mask (nz (x i))) := by
  refine a.len.mask fun _ l j ↦ ?_
  exact ((a.pull l).get (i := fun u ↦ u.2) j).iff fun _ ↦ by simp [nz]

theorem residualCode {B : ∀ i, Matrix (Fin (n i)) (Fin (n i)) (ZMod 2)}
    (a : SP E (fun i ↦ matrix (B i))) (b : SP E (fun i ↦ vector (x i))) :
    SP E (fun i ↦ vector (residual (B i) (x i))) :=
  difference b (imageCode a a.len b)

end GroupOptimization.GeneralDeltaIP.BinaryCode
