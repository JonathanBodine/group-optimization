import GroupOptimization.DeltaModularIP.Shared.RecoverRegular.RegularFromCap
import GroupOptimization.DeltaModularIP.Shared.DisplayTree.DisplayOrder
import GroupOptimization.DeltaModularIP.Shared.DisplayTree.DisplayProduct
import GroupOptimization.DeltaModularIP.Shared.DisplayTree.DisplayUnit

/-! # Starting a display plan from a recovered TU comparison -/

namespace GroupOptimization.DeltaModularIP.Shared.DisplayTree

open GroupSFM GroupSFM.Machine GroupConstrainedIP Certificates Gain
open TrimodularIP.Margin TrimodularIP.Program Binary Saturation Cap
open scoped Classical

private theorem reduceTU {Ω : Type} {E : Env Ω} {n p : Ω → ℕ}
    {M : ∀ i, Matrix (Fin (p i)) (Fin (n i)) ℤ}
    (mat : SP E (fun i ↦ .integerMatrix (M i))) (tu : ∀ i, (M i).IsTotallyUnimodular) :
    SP E (fun i ↦ BinaryCode.matrix ((M i).map (Int.castRingHom (ZMod 2)))) := by
  refine mat.len.vec fun _ l j ↦ ?_
  have row := (mat.pull l).get (i := fun i ↦ i.2) j
  refine row.len.vec fun F t k ↦ ?_
  refine (((row.pull t).entry k).eqQ (Run.zeroQ F)).neg.iff fun i ↦ ?_
  obtain ⟨s,eq⟩ := (tu i.1.1).apply i.1.2 i.2
  change ((M i.1.1 i.1.2 i.2 : ℚ) ≠ 0) ↔ ((M i.1.1 i.1.2 i.2 : ZMod 2) ≠ 0)
  rw [← eq]
  cases s <;> decide

theorem prepareFromPlan :
    open Finset Matrix Module Function in
    open Assembly Packing Stable in
    ∀ D a, Plan (level D a) (level D a) →
      ConvertAt (closeDisplay a) (prepared (level D a) (level D a)) D := by
  intro D a plan
  apply Cut.compile
  let Ω := Cut.Source (closeDisplay a) D
  let src := fun i : Ω ↦ i.input
  have input : Binary src src := Act.arg _ rfl
  have arg : Binary src (fun i ↦ RecoverRegular.capSource i.H) :=
    input.fst.pair (input.snd.fst.pair input.snd.snd.fst)
  have size := (indexBound arg.snd.snd.len).add (indexBound arg.snd.fst)
  obtain ⟨q,d,e,run⟩ := RecoverRegular.ridge D a
  obtain ⟨v,code,ok⟩ := subroutine (q := q) (d := d) (e := e) arg size
    (fun i ↦ run i.H (rho_le_iff.mp i.cap) i.valid)
  choose p M realizes near eq using ok
  have mat := (show Binary src v from code).congr eq
  let A := fun i ↦ (M i).map (Int.castRingHom (ZMod 2))
  have bits : Binary src (fun i ↦ BinaryCode.matrix (A i)) :=
    Binary.map arg.fst mat fun _ data ↦ reduceTU (M := M) data (fun i ↦ (realizes i).1)
  have signed : Binary src (fun i ↦ SignTable.source (A i)) := arg.fst.pair (arg.snd.fst.pair bits)
  refine bitRun_iff.mp (plan (H := fun i : Ω ↦ i.H) (A := A)
    (bitData_iff.mpr arg) (bitData_iff.mpr signed)
    (fun i ↦ ⟨_,M i,(realizes i).1,rfl⟩) ?_)
  intro i
  exact Nat.add_le_add (Nat.mul_le_mul_left 2 i.cap)
    ((codimSum_le_twice_distance _ _).trans (Nat.mul_le_mul_left 2 (near i)))

end GroupOptimization.DeltaModularIP.Shared.DisplayTree

/-! # Uniform reduction to a product of clean centers -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.DisplayTree

open Finset Matrix Module Function
open Binary Saturation Cap
open scoped Classical

theorem planCode :
    open GroupSFM GroupSFM.Machine GroupConstrainedIP Assembly Packing Stable in
    open Gain in
    ∀ t h, h ≤ t → Plan t h := planOfSteps single children

theorem prepare :
    open GroupSFM GroupSFM.Machine GroupConstrainedIP Assembly Packing Stable in
    open Gain in
    ∀ D a, ConvertAt (closeDisplay a) (prepared (level D a) (level D a)) D := fun D a ↦ prepareFromPlan D a (planCode _ _ le_rfl)

end GroupOptimization.DeltaModularIP.Shared.DisplayTree

end

/-! # What remains after computing the clean centers -/

