import GeneralDeltaIP.CutPrice.Code
import GeneralDeltaIP.CutPrice.Prices
import GeneralDeltaIP.CutRows.Results

/-! # Cap-halving pricing from a mask -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Gain.Cut

open Finset Matrix Module Cap
open scoped Classical

open GroupSFM GroupSFM.Machine GroupConstrainedIP TrimodularIP.Margin

theorem make : Make := by
  intro D C a k
  apply compile
  let A := Source (supplied C a k) D
  let src := fun i : A ↦ i.input
  have arg : Binary src src := Binary.arg _ _
  choose s eq small low using fun i : A ↦ i.valid.2
  have bits : Binary src (fun i ↦ mask (s i)) := arg.snd.snd.snd.congr eq
  have H : Binary src (fun i ↦ .integerMatrix i.H) := arg.snd.snd.fst
  obtain ⟨L,left,hl⟩ := shoreCode false arg.fst H bits
  obtain ⟨R,right,hr⟩ := shoreCode true arg.fst H bits
  have l (i : A) : Projects (rowSpace i.H) (s i) false (L i) :=
    ⟨(hl i).1,(hl i).2.1,(hl i).2.2⟩
  have r (i : A) : Projects (rowSpace i.H) (s i) true (R i) :=
    ⟨(hr i).1,(hr i).2.1,(hr i).2.2⟩
  obtain ⟨B,code,ok⟩ := complete arg.fst H bits left right (fun i ↦ i.full) l r
  refine code.result fun i ↦ ⟨B i,rfl,?_⟩
  obtain ⟨full,same,extra⟩ := ok i
  obtain ⟨sub,dist,cap⟩ := separate_eq (rowSpace i.H) (s i)
  refine ⟨⟨full,?_,?_⟩,?_,?_⟩
  · rw [same,cap]
    exact (Nat.mul_le_mul (low i false) (low i true)).trans (le_max_right _ _)
  · rw [same,extra]
    exact glued_ok (l i) (r i) i.cap i.valid.1 (low i)
  · rw [same,dist]
    exact small i
  rw [same]
  exact fun _ ↦ sub

theorem price : Price := priceFromMake make

theorem halve : Halve := by
  intro D g a k hd next
  exact weaken (fun _ X z cap h ↦ ⟨cap,to_supplied X z cap h⟩) (price D _ g a k hd next)

end GroupOptimization.GeneralDeltaIP.Gain.Cut
