import GroupOptimization.DeltaModularIP.Shared.Stable.BonusScheme
import GroupOptimization.DeltaModularIP.Shared.Terrain.FarmRound

/-! # Reducing the entire tree to independent assertions on a single stack -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Terrain

open Finset Matrix Module Function
open Gain
open GroupOptimization.DeltaModularIP.Shared.Flow
open scoped Classical

open DisplayTree Terminals Binary

theorem treeLaws :
    ∀ P, Admits P → ∀ h, Admits (tree P h) := by
  intro P base h
  induction h with
  | zero => exact base
  | succ h ih => exact admitsEither _ _ base (together _ _ ih ih)

private theorem emptyWing (q : ℕ) (X : Rational 0) : WingFamily q 0 X := by
  obtain ⟨T,hT⟩ := Cap.exists_presentation X
  rw [← hT.2]
  apply wingRegular
  exact (integralKernel T).mp fun _ _ ↦ ⟨0,mulVec_zero _,fun j ↦ Fin.elim0 j⟩

theorem bothCases :
    DualCase → ∀ q h, divisible (products (reported q) h) := by
  intro solve q h a d hd
  obtain ⟨P,adm,rep⟩ := solve q
  have read := treeReads _ _ (orientation rep) (fun X ↦ Or.inl (emptyWing q X)) h
  obtain ⟨B,pos,split⟩ := splitting _ (treeLaws _ (admitsEither _ _ (wings q) adm) h) a d hd
  refine ⟨B,pos,?_⟩
  rintro n s r T W le fr ⟨z,ok⟩
  exact split T W le fr (read _ _ z ok)

end GroupOptimization.DeltaModularIP.Shared.Terrain

end

/-! # Conformal gain splitting on every product returned by the comparison

The flexible factor is the kernel of equations defining a signed
potential space with private rows. The other orientation is handled
by zero pins on the private flow blocks. Only the two base pricing
programs for one factor remain as algorithmic inputs.
-/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Terrain

open Finset Matrix Module Function
open Gain
open GroupOptimization.DeltaModularIP.Shared.Flow
open scoped Classical

theorem privateFlex :
    ∀ q H a d, Flexible (views q (some H)) a d :=
  fun q H a d ↦ schemeFlex _ q a d (choices q H d)

theorem privateFamily :
    ∀ q, Admits (views q none) := by
  intro q
  refine ⟨copies q,restriction q,fun c ↦ ?_⟩
  obtain ⟨H,pass⟩ := heights q c
  exact ⟨_,sign q H,pass,fun a d _ ↦ privateFlex q H a d⟩

theorem dualCase : DualCase :=
  fun q ↦ ⟨_,privateFamily q,fun F ok ↦ display F ok⟩

theorem signedSplitting :
    ∀ q h, Terminals.divisible (DisplayTree.products (Terminals.reported q) h) := bothCases dualCase

end GroupOptimization.DeltaModularIP.Shared.Terrain

end

/-! # Compiled rounding on signed placements with the prescribed gain -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Terrain.Sorted

open Finset
open scoped Classical

open GroupOptimization.DeltaModularIP.Shared.Terrain.Sorted.Cube Stable GroupSFM GroupSFM.Machine TrimodularIP.Margin

theorem farmRound : FarmRound := by
  obtain ⟨select,sel,code⟩ := plainSiteOracle
  refine ⟨select,sel,?_⟩
  intro Ω src q g n s p F L γ y seed data lab labels ok pack size v
  have arg := schemeCode (F := F) (y := y) code seed data ok v
  have test := tests (F := F) (y := y) (γ := γ) (L := L) code seed data ok v lab labels
  have spec (i : Ω) := layerBonus _ _ (pack i) (weights_nonneg (ok i) sel (y i))
  have card (i : Ω) : Fintype.card (L i).G ≤ g := by
    rw [Fintype.card_congr (L i).e.symm,Fintype.card_fin]
    exact size i
  obtain ⟨r,ans,res⟩ := Bonus.pricing (g := g) (d := 3) (r := q) seed arg test
    (fun i ↦ checkable (card i)) (fun i ↦ (spec i).1) (fun i ↦ (spec i).2.1)
  refine ⟨fun i ↦ decode (F i) select (y i) (r i), ?_,
    fun i ↦ decode_answer (ok i) sel (pack i) (ans i)⟩
  have got := bitData_iff.mp res
  obtain ⟨x,b⟩ := wordCode (F := F) (y := y) code seed data ok v (maskCode got.snd)
  have flag := Binary.map (bitData_iff.mp seed) (got.fst.pair (bitData_iff.mp b))
    (z := fun i ↦ .bit (decide (decode (F i) select (y i) (r i)).yes))
    fun _ h ↦ (h.fst.conj h.snd).iff fun _ ↦ Iff.rfl
  exact bitData_iff.mpr (flag.pair (bitData_iff.mp x))

end GroupOptimization.DeltaModularIP.Shared.Terrain.Sorted

end
