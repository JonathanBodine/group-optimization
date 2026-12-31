import GeneralDeltaChallenges.TrialList
import GeneralDeltaIP.WalkPattern.Results
import GeneralDeltaIP.PeelAssembly.Results
import GeneralDeltaIP.WalkLoss.Results
import GeneralDeltaIP.SmallSets.Basic

/-! # A positive trial always cuts out an odd region -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Stable.Scan

open Finset
open scoped Classical

open WalkLP

variable {V : Type} [Fintype V] (L : Numbering V) {G : Graph V} {A : Finset V}
    {w : V → ℤ} {Z : Solution V} {z : V} {S : Finset V} {K r : ℕ}

theorem path_info (cert : (model G A w).Cert Z) {j : ℕ}
    (good : 0 < (current L G A Z z j).1) :
    let D := Peel.path L z (current L G A Z z j).2
    Thin D (z,false) (z,true) ∧ ∀ u v, (u,v) ∈ D → arc G A u v := by
  obtain ⟨thin,sub⟩ := (Peel.allResiduals L ((routed G A w Z cert).1 z) j).2.2.2 good
  refine ⟨thin,fun u v mem ↦ ?_⟩
  have pos : 0 < traffic G A Z z u v := (mem_filter.mp (sub mem)).2
  by_contra h
  simp [traffic,h] at pos

theorem valid (cert : (model G A w).Cert Z)
    (i : Fin (trials L K).n) (ready : (array L G A Z K i).ready) :
    let a := array L G A Z K i
    a.block ⊆ A ∧ Odd G a.block ∧ a.chosen ⊆ a.block := by
  let d := (trials L K).e i
  obtain ⟨thin,active⟩ := path_info L cert (z := d.1) (j := d.2.1.val) ready
  obtain ⟨sub,odd⟩ := touchedOdd thin active
  exact ⟨sub,odd,filter_subset _ _⟩

theorem positive (cert : (model G A w).Cert Z)
    (h : ∃ i, (array L G A Z K i).ready) : 0 < ∑ z, amount Z z := by
  obtain ⟨i,hi⟩ := h
  let d := (trials L K).e i
  have flow := (routed G A w Z cert).1
  have step := Peel.allResiduals L (flow d.1) d.2.1.val
  exact sum_pos' (fun z _ ↦ (flow z).1) ⟨d.1,mem_univ _,lt_of_lt_of_le hi step.2.1⟩

end GroupOptimization.GeneralDeltaIP.Stable.Scan
