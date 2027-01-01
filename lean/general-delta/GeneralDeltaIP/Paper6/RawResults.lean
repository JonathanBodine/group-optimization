import GeneralDeltaIP.Paper6.RawClear

/-! # Uniform pivot clearing, including empty blocks -/

noncomputable section

set_option autoImplicit false

namespace GroupOptimization.GeneralDeltaIP.Paper.S6.Arity.Local

open Matrix Function Polyhedra
open GroupSFM GroupSFM.Machine GroupConstrainedIP
open TrimodularIP.Margin
open PathTest (points)
open scoped Classical

variable {Ω : Type} {E : Env Ω} {h m n v : Ω → ℕ}
  {B : ∀ i, Input (h i) (m i) (n i)}

open Binary PortMinor Charts

theorem rawCode : RawCode := by
  intro Ω src h m n R data good
  have full (i) : LinearIndependent ℚ (overQ (R i).M).row := (good i).full
  let I := fun i ↦ Normal.cols (full i)
  have hi := fun i ↦ Wing.greedy (good i).tu (full i)
  refine ⟨fun i ↦ (R i).clear (I i),bitData_iff.mpr ?_,fun i ↦
    ⟨Raw.ready (good i) (hi i),Raw.sameRows (hi i)⟩⟩
  have arg := bitData_iff.mp data
  refine Binary.map arg.fst.fst arg fun E d ↦ ?_
  have dim : SP E (fun i ↦ .idx (n i)) := d.fst.snd.fst
  obtain ⟨chart,keys⟩ := Wing.chartCode (A := fun i ↦ (R i).M)
    dim d.fst.snd.snd (fun i ↦ (good i).tu) full
  have site : SP E (fun i ↦ .integerMatrix (R i).P) := d.snd
  refine (d.fst.fst.both (dim.both chart)).both (site.len.vec fun F l j ↦ ?_)
  exact Wing.wipeCode (A := fun i : Steps m ↦ (R i.1).M)
    (J := fun i ↦ I i.1) (chart.pull l) (keys.pull l)
    ((site.pull l).get (i := fun i ↦ i.2) j)

end GroupOptimization.GeneralDeltaIP.Paper.S6.Arity.Local
