import GeneralDeltaIP.Envelope.Results
import GeneralDeltaIP.EnvelopeEnumerate.Results
import GeneralDeltaIP.EnvelopeEncodable.Results
import GroupOptimization.Minimization.BatchProgram

/-! # Computing the list of candidate extensions -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Envelope

open Finset Matrix Module Function
open GroupSFM GroupSFM.Machine GroupConstrainedIP Subdivision BinaryCode PathTest
open scoped Classical

theorem enumerate : Enumerate := enumerate_of encodable

theorem listCode : ListCode := by
  intro b Ω E r n A width data
  obtain ⟨l,F,code,covers⟩ := enumerate b width data
  refine ⟨l,fun i j ↦ enlarge (A i) (F i j),?_,fun _ _ ↦ enlarge_bound _ _,?_⟩
  · refine code.len.vec fun _ pull j ↦ ?_
    have child := (code.pull pull).get (i := fun u ↦ u.2) j
    exact Run.concat (U := fun u : Machine.Steps l ↦ Fin (n u.1) → ZMod 2) (encode := fun _ ↦ BinaryCode.vector)
      (x := fun i ↦ (A i.1).row) (y := fun i ↦ (F i.1 i.2).row) (data.pull pull) child
  intro i hi
  obtain ⟨B,guess,ok⟩ := extension (A i) hi
  obtain ⟨j,hj⟩ := covers i B guess
  exact ⟨j,by simpa only [hj] using ok⟩

end GroupOptimization.GeneralDeltaIP.Envelope
