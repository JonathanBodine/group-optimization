import TrimodularIP.BitCode.LeafCode

/-! # One trial in the enclosing arithmetic time bound -/

noncomputable section

namespace GroupOptimization.TrimodularIP.Nearby.Node

open Matrix Circuits Polyhedra IP GroupConstrainedIP Certificates GroupSFM GroupSFM.Machine Program
open scoped Classical

variable {Ω : Type} {E : Env Ω} {A : Ω → Node}

theorem missAct (h : Act E (fun i ↦ (A i).source)) : Act E (fun _ ↦ Job.miss) :=
  mapAct h.fst.fst h fun D _ ↦ (Run.no D).both (.no D)

theorem positiveAct {v : Ω → Value} (h : Act E (fun i ↦ (A i).source))
    (out : Act E v) (hv : ∀ i, (A i).positive (v i)) :
    Computes E (fun i ↦ (A i).reply 0) := by
  choose x z y e he ok using hv
  have hh := (actCongr out e).fst
  have hx : Act E (fun i ↦ .integerVector (x i)) :=
    mapAct h.fst.fst hh fun _ t ↦ t.fractionValues.congr fun i ↦ congrArg Value.rats (he i)
  refine ⟨fun i ↦ (A i).comparison (x i), ?_, ok⟩
  exact mapAct h.fst.fst (h.pair hx) fun _ d ↦ comparisonCode d.fst d.snd

theorem activeAct (h : Act E (fun i ↦ (A i).source)) (hc : ∀ i, (A i).compatible) :
    Computes E (fun i ↦ (A i).reply 0) := by
  have sol : Act E (fun i ↦ (A i).solve) :=
    mapAct h.fst.fst h fun _ t ↦ solveCode t
  choose b v e hno hy using fun i ↦ (A i).evaluate (hc i)
  have r := actCongr sol e
  let C := fun i ↦ b i = true
  have test : Act E (fun i ↦ .bit (decide (C i))) :=
    actCongr r.fst.fst fun i ↦ by simp [C]
  refine branchAct test ?_ ?_
  · exact positiveAct (A := fun i : {i // C i} ↦ A i.val)
      (actOn h C) (actOn r.snd C) fun i ↦ hy i.val i.property
  exact ⟨_, missAct (actOn h fun i ↦ ¬ C i), fun i ↦ hno i.val (Bool.eq_false_iff.mpr i.2)⟩

/-- Mask compatibility, face optimization and the final objective comparison
all use the original time parameter, irrespective of the threshold width. -/
theorem leafAct (h : Act E (fun i ↦ (A i).source)) :
    Computes E (fun i ↦ (A i).reply 0) := by
  let C := fun i ↦ (A i).compatible
  have test : Act E (fun i ↦ .bit (decide (C i))) :=
    computeAct h.fst.fst h fun _ hs t ↦ compatibleCode hs t
  refine branchAct test ?_ ?_
  · exact activeAct (A := fun i : {i // C i} ↦ A i.val) (actOn h C) fun i ↦ i.property
  exact ⟨_, missAct (actOn h fun i ↦ ¬ C i), fun i ↦ (A i.1).incompatible i.2⟩

end GroupOptimization.TrimodularIP.Nearby.Node
