import GeneralDeltaIP.ReadingPrice.Reply
import GeneralDeltaIP.ReadingLabels.Results
import GeneralDeltaIP.ReadingDecode.Results
import GeneralDeltaIP.ReadingOffset.Results
import GeneralDeltaIP.ReadingBoundsCode.Results
import GeneralDeltaIP.BoxBranch.Results

/-! # Pricing signed readings using bounded potential optimization -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Gain.Reading

open Finset Matrix Module Cap
open scoped Classical

open GroupSFM GroupSFM.Machine GroupConstrainedIP TrimodularIP.Margin

variable {Ω : Type} {src : Ω → Value} {J : Ω → Base} {B : ∀ i, Chart (J i).n}
    {I : ∀ i, Box (J i).n} {z c : ∀ i, Fin (J i).n → ℤ} {g q D : ℕ}

theorem solve (h : ∀ i, (J i).Ready (display q) D g)
    (I : ∀ i, Box (J i).n) (c : ∀ i, Fin (J i).n → ℤ) :
    Procedure (fun i ↦ (J i).input (I i) (c i)) (fun i ↦ (J i).optimal (I i) (c i)) := by
  choose B extra space ready using fun i ↦ (h i).display
  let src := fun i ↦ (J i).input (I i) (c i)
  have arg : Binary src src := Binary.arg _ _
  have info : Binary src (fun i ↦ (B i).input) := arg.snd.snd.fst.congr extra
  obtain ⟨z,off,zok⟩ := offsetCode (J := J) (B := B) (I := I) (c := c)
    (fun i ↦ (h i).full) space arg info
  have size : Binary src (fun i ↦ .idx (B i).m) := Binary.map arg.fst info fun _ d ↦ d.snd.len
  have lab := shiftedCode (L := fun i ↦ (J i).L) (A := fun i ↦ (B i).A) (z := z)
    arg.fst size info.fst arg.snd.snd.snd.fst off
  have pr := priceCode (A := fun i ↦ (B i).A) (c := c)
    arg.fst size info.fst arg.snd.snd.snd.snd.snd
  have raw := size.pair (info.fst.pair (arg.snd.snd.snd.snd.fst.pair off))
  have rows := Binary.map arg.fst raw fun _ d ↦ systemCode (A := fun i ↦ (B i).A)
    (I := I) (z := z) d.fst d.snd.fst d.snd.snd.fst d.snd.snd.snd
  have ok := Binary.map arg.fst raw fun _ d ↦ constantsCode (A := fun i ↦ (B i).A)
    (I := I) (z := z) d.fst d.snd.fst d.snd.snd.fst d.snd.snd.snd
  obtain ⟨a,valid,code⟩ := Stable.Box.optimize (n := fun i ↦ (B i).m)
    (C := fun i ↦ system (B i).A (I i) (z i))
    (w := fun i ↦ price (B i).A (c i)) (L := fun i ↦ shifted (B i).A (J i).L (z i))
    (g := g) (r := q) (arg.fst.pair (rows.pair (pr.pair lab)))
    (fun i ↦ (h i).order) (fun i ↦ transferPacking _ _ _ (ready i).packing)
  have result := replyCode (J := J) (B := B) (c := c) (I := I)
    (a := a) (z := z) arg info off ok code
  exact result.result fun i ↦ decode _ _ _ _ _ _ (space i) (ready i) (zok i) (valid i)

end GroupOptimization.GeneralDeltaIP.Gain.Reading
