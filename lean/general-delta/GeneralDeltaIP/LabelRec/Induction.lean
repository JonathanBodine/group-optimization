import GeneralDeltaIP.LabelRec.Base
import GeneralDeltaIP.LabelBranch.Results

/-! # Recursive calls with the residual target -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Stable.Labelled

open Finset
open scoped Classical

open GroupSFM GroupSFM.Machine GroupConstrainedIP TrimodularIP.Margin

variable {Ω : Type} {src : Ω → Value} {n m : Ω → ℕ} {G : ∀ i, Graph (Fin (n i))}
    {A : ∀ i, Finset (Fin (n i))} {L : ∀ i, Labelling.{0} (n i)}
    {w : ∀ i, Fin (n i) → ℤ} {r g : ℕ}

theorem cutStep (code : At g r) : OnCut g (r+1) := by
  intro Ω src n G A L w a arg data size pack ok
  let C := fun i ↦ enabled (G i) (a i)
  have flag : Binary src (fun i ↦ .bit (decide (C i))) := by
    refine Binary.map arg.fst.fst (arg.fst.snd.fst.pair data) fun _ x ↦ ?_
    exact (x.snd.fst.conj (independentCode (G := G) (P := fun i ↦ (a i).chosen)
      x.fst x.snd.snd.snd)).iff fun _ ↦ Iff.rfl
  let π := Subtype.val (p := C)
  let σ := Subtype.val (p := fun i ↦ ¬ C i)
  obtain ⟨b,hb,good⟩ := liftCode code (arg.pull π) (data.pull π)
    (fun i ↦ size i.1) (fun i ↦ pack i.1) (fun i ↦ ok i.1 i.property.1) (fun i ↦ i.property)
  obtain ⟨c,hc,bad⟩ := noneEnabled (a := fun i ↦ a (σ i)) (arg.pull σ) (fun i ↦ i.property)
  let ans : ∀ i, Reply (Fin (n i)) := fun i ↦ if h : C i then b ⟨i,h⟩ else c ⟨i,h⟩
  refine ⟨ans,?_,Binary.split flag ?_ ?_⟩
  · intro i
    dsimp only [ans]
    split
    · next h =>
      exact ⟨(hb ⟨i,h⟩).1,fun Y hy same ↦ (hb ⟨i,h⟩).2 Y hy same.2⟩
    · next h => exact hc ⟨i,h⟩
  · exact good.congr fun i ↦ by dsimp only [ans]; rw [dite_eq_left i.property]
  exact bad.congr fun i ↦ by dsimp only [ans]; rw [dite_eq_right i.property]

end GroupOptimization.GeneralDeltaIP.Stable.Labelled
