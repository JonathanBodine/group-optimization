import GeneralDeltaIP.Lattice.Table
import GeneralDeltaIP.Reading.Data
import TrimodularIP.Reduction.Lineality

/-!
# Constructing the quotient at a pivot

The only size supplied to the quotient program in addition to the input
dimension and singleton group order is the fixed index bound `Δ`.
-/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Pivot.Data

open Matrix Polyhedra IP GroupConstrainedIP Certificates GroupSFM GroupSFM.Machine
open TrimodularIP.Program

variable {Δ : ℕ} {Ω : Type} {E : Env Ω} {I : Ω → Instance}
  {F : ∀ i, Data (I i)} {R : ∀ i, Labelling.{0} (I i).n}
  {Q : ∀ i, Window.Query (I i) Δ}

/-- Computing a table supplies usable labels on the pivot coordinates. -/
theorem tableAct (u : Act E (fun _ ↦ Seed.seed true))
    (hn : Act E (fun i ↦ .idx (I i).n))
    (data : Act E (fun i ↦ (F i).input)) (h : ∀ i, (F i).Valid Δ) :
    ∃ R : ∀ i, Labelling.{0} (I i).n, Act E (fun i ↦ (R i).input) ∧
      ∀ i, GeneralDeltaIP.Lattice.IsTable (F i).B (R i) := by
  obtain ⟨q, d, e, run⟩ := GeneralDeltaIP.Lattice.tableProgram
  have t := TrimodularIP.Lineality.labels u hn
  have cap : Act E (fun _ ↦ .idx Δ) := mapAct u hn fun D _ ↦ Run.const D Δ
  have sz := ((indexBound hn).add (.const 1)).add (.const Δ)
  obtain ⟨out, hout, ok⟩ := subroutine ((t.pair data.fst).pair cap) sz fun i ↦
    run Δ (I i).n (TrimodularIP.Short.trivialLabels (I i).n) (F i).B
      (h i).nonsingular (h i).det_le
  choose R hR using ok
  exact ⟨R, (actCongr hout fun i ↦ (hR i).1).snd, fun i ↦ (hR i).2⟩

end GroupOptimization.GeneralDeltaIP.Pivot.Data
