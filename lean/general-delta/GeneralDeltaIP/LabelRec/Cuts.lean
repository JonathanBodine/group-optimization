import GeneralDeltaIP.LabelRec.Base
import GeneralDeltaIP.GoodPrice.Results
import GeneralDeltaIP.ValueRec.Results

/-! # A list of cuts from an adjusted objective over the full graph -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Stable.Labelled

open Finset
open scoped Classical

open GroupSFM GroupSFM.Machine GroupConstrainedIP TrimodularIP.Margin

variable {Ω : Type} {src : Ω → Value} {n m : Ω → ℕ} {G : ∀ i, Graph (Fin (n i))}
    {A : ∀ i, Finset (Fin (n i))} {L : ∀ i, Labelling.{0} (n i)}
    {w : ∀ i, Fin (n i) → ℤ} {r g : ℕ}

/-- The new core may depend on the adjusted prices. The recursive
subproblem below will always use the full active graph and its
original profits. -/
theorem cuts (r : ℕ) {v : ∀ i, Fin (n i) → ℤ}
    (arg : Binary src (fun i ↦ request (G i) (A i) (L i) (w i)))
    (prices : Binary src (fun i ↦ (Numbering.fin (n i)).weights (v i)))
    (pack : ∀ i, Pack (G i) (A i) r) :
    ∃ m : Ω → ℕ, ∃ a : ∀ i, Fin (m i) → Cut (Fin (n i)),
      (∀ i j, sound (G i) (A i) (a i j)) ∧
      (∀ i Y, accepts (G i) (A i) (L i) Y → goodPrice (G i) (A i) (v i) Y →
        ∃ j, agrees (a i j) Y) ∧
      Binary src (fun i ↦ offers (Numbering.fin (n i)) (a i)) := by
  have seed : Binary src (fun _ ↦ Seed.seed true) := arg.fst.fst
  obtain ⟨x,ok,masks⟩ := Relax.coreCode (G := G) (A := A) seed arg.fst.snd.fst arg.fst.snd.snd.fst prices
  have facts (i) : Relax.CoreFacts (G i) (A i) (v i) (x i) := by
    obtain ⟨opt,μ,p⟩ := ok i
    exact Relax.persistent _ _ _ _ _ opt p
  have masked := Binary.map seed (prices.pair masks.snd) fun _ d ↦
    maskCode (w := v) (A := fun i ↦ Relax.core (x i)) d.fst d.snd
  obtain ⟨k,a,spec,data⟩ := scanCode trialList r (G := G) seed arg.fst.snd.fst masks.snd masked
    (fun i ↦ Pack.mono (pack i) (facts i).core_sub) (fun i ↦ (facts i).supported)
  refine ⟨k,a,?_,?_,data⟩
  · intro i j ready
    obtain ⟨sub,odd,inside⟩ := (spec i).sound j ready
    exact ⟨sub.trans (facts i).core_sub,odd,inside⟩
  intro i Y h good
  obtain ⟨j,on,eq⟩ := goodCapture _ _ _ _ h.1 h.2.1 good _ (ok i).1 (facts i) _ (spec i)
  have dec : (fun a b : Fin (n i) ↦ Classical.propDecidable (a = b)) =
      (inferInstance : DecidableEq (Fin (n i))) := Subsingleton.elim _ _
  rw [dec] at eq
  exact ⟨j,on,eq.symm⟩

end GroupOptimization.GeneralDeltaIP.Stable.Labelled
