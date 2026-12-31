import GeneralDeltaIP.ReadingProgram.Prepare
import GeneralDeltaIP.ReadingBuildCode.Results
import GeneralDeltaIP.Preprocess.Results
import GeneralDeltaIP.ReadingPrice.Results
import GeneralDeltaIP.PairPricing.Transfer

/-! # Grounded potential pricing using only the displayed incidence matrix -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Gain.Reading

open Finset Matrix Module Cap
open scoped Classical

open GroupSFM GroupSFM.Machine GroupConstrainedIP TrimodularIP.Margin

theorem compileChart (D : ℕ) : Preprocess (supplied D) (display (Nat.log 2 D)) := by
  intro Ω src n X v h seed data
  choose m A eq spaceEq simple root using fun i ↦ (h i).2
  have matrix : Binary src (fun i ↦ raw (A i)) := data.congr eq
  refine ⟨fun i ↦ (prepare (A i)).input,?_,?_⟩
  · intro i
    have bound : rho (space (A i)) ≤ D := (spaceEq i) ▸ (h i).1
    obtain ⟨e,good⟩ := prepared _ (simple i) (root i) bound
    exact ⟨prepare (A i),rfl,(spaceEq i).trans e,good⟩
  refine Binary.map seed matrix fun E a ↦ ?_
  exact a.snd.both (buildCode (A := A) a.fst a.snd
    (fun i r ↦ (build_sound (simple i) r).small))

theorem program : Program := fun D ↦ Preprocess.price (compileChart D) (pricing _ D)

theorem withWings : WithWings := by
  intro E s D pos both price
  exact mixedTransfer E _ s (Nat.log 2 D) D pos both (pure D) price (program D)

end GroupOptimization.GeneralDeltaIP.Gain.Reading
