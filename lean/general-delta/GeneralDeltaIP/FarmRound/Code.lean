import GeneralDeltaIP.FarmRound.CodeWord
import GeneralDeltaIP.FarmRound.CodeValues

/-! # Compiling the joint rounding scheme from site data and doubled heights -/

namespace GroupOptimization.GeneralDeltaIP.Terrain.Sorted.Cube

open GroupSFM GroupSFM.Machine TrimodularIP.Margin

theorem schemeCode {select : Site.Selector} {Ω : Type} {src : Ω → Value} {n s : Ω → ℕ}
    {F : ∀ i, Farm (n i) (s i)} {y : ∀ i, Fin (n i) → ℤ} (sel : SelCode select)
    (seed : BitData src (fun _ ↦ .pair (.idx 1) (.rat 1)))
    (data : BitData src (fun i ↦ (F i).input))
    (ok : ∀ i, (F i).Valid) (v : BitData src (fun i ↦ .integerVector (y i))) :
    BitData src (fun i ↦ (scheme (F i) select (y i)).input) := by
  rw [bitData_iff] at seed data v ⊢
  have count : Binary src (fun i ↦ .idx (s i)) := Binary.map seed data.snd.fst fun _ h ↦ h.len
  let key := Binary.arg (fun i : Steps s ↦ src i.1) (fun i ↦ .idx i.2.val)
  have price := weightsCode (F := fun i : Steps s ↦ F i.1) (j := fun i ↦ i.2) sel
    (key.fst.seq (seed.pull Sigma.fst)) (key.fst.seq (data.pull Sigma.fst))
    (fun i ↦ ok i.1) (key.fst.seq (v.pull Sigma.fst)) key.snd
  let w := fun i j ↦ Cubic.weights (curve (F i) select (y i) j)
  have arr : Binary src (fun i ↦ .vec (s i) fun j ↦ .integerVector (w i j)) :=
    Binary.tab count price
  refine Binary.map seed (data.pair arr) fun _ h ↦ ?_
  exact layerBonusCode (A := fun i ↦ (F i).path) (w := w)
    h.fst.fst h.fst.snd.fst.len h.fst.snd.snd h.snd

end GroupOptimization.GeneralDeltaIP.Terrain.Sorted.Cube
