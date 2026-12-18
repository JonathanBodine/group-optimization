import OAI.Optimization.LinearProgramming.Geometry.OracleAssembly
import OAI.Optimization.LinearProgramming.Geometry.LabelProcedureCode
import OAI.Optimization.LinearProgramming.Geometry.BorderBatchRAM
import OAI.Optimization.LinearProgramming.Geometry.LabelBatchInputs
import OAI.Optimization.LinearProgramming.Geometry.RawLabelCopy
import OAI.Optimization.LinearProgramming.Geometry.RawLabelTape
import OAI.Optimization.LinearProgramming.Geometry.LabelHeader

/-! One uniform scalar-oracle RAM for a designated geometric label, both as a callable
subroutine and from the bare dimensions, matrix entries, prices and designated coordinate. -/
namespace OAI
namespace Optimization
namespace LinearProgramming
namespace Geometry

open RAM RAM.Block Contract OracleSegments Matrix

variable {r s n : ℕ}

def geometricLabelWidth (r n e g H : ℕ) : ℕ :=
  LabelRAM.width r n (BorderBatch.batchLocalWidth n e g) (BorderBatch.batchIncrement n e g) H

/-- The actual linked degree-dependent computation at the caller's supplied buffer
addresses. Its physical query instruction sends the canonical nonzero minor words. -/
theorem geometricLabelProcedure_run (D : Matrix (Fin r) (Fin n) ℚ) (E : Matrix (Fin s) (Fin n) ℚ)
    (q : PriceGame.Query n) (o : ScalarOracle ℚ) (base : Memory ℚ) (before : Contract.History ℚ)
    (x : LabelInput.Buffers r s n) (hdr : LabelInput.Header x D E q.prices q.index base)
    (e g H : ℕ) (hD : LinearIndependent ℚ D.row) (hrn : r≤n) (safe : RowRAM.Within H base)
    (hmat : ∀ i j, ratBits (D i j) ≤ e) (hprice : ∀ j, ratBits (q.prices j) ≤ e)
    (service : BorderBatch.Responds D E (fun v => ratBits v ≤ g) o) :
    ∃ t final k, k+3 ≤ LabelRAM.time r n (BorderBatch.batchTime r n) ∧
      Runs geometricLabelProcedure o (RowRAM.Within (geometricLabelWidth r n e g H)) base before k t final ∧
      (∀ a, 64≤a → a<x.layout.triples → t.data a=base.data a) ∧ LabelRAM.HeaderPreserved base t ∧
      LabelRAM.Result (BorderBatch.keyPacket D E) D q before t final ∧
      LabelRAM.Split BorderBatch.batchProgram o (RowRAM.Within (geometricLabelWidth r n e g H)) base before k t final := by
  have post : PostPivotLayout.Inputs r (base.index 134) x.layout.scratch q.index base :=
    hdr.batch.roundedAddr.symm ▸ hdr.post
  have capacity : base.index 134+r*n≤x.layout.scratch := hdr.batch.roundedAddr.symm ▸ x.rounded_end_le_scratch
  obtain ⟨t,final,k,hk,run,⟨u,kept,frame⟩,header,result,splitRun⟩ := LabelRAM.segment_run
    BorderBatch.batchProgram o (BorderBatch.keyPacket D E) D q base before (fun m _ => BorderBatch.PreservesInput x.layout base m)
    (BorderBatch.batchLocalWidth n e g) (BorderBatch.batchIncrement n e g) (BorderBatch.batchTime r n) H x.layout.scratch
    hdr.prefix hD post capacity safe hdr.border.aux_stable (fun _ _ _ => rfl)
    (BorderBatch.batch_sound D E q.prices base e g o hdr.border hD hrn hmat hprice service)
  refine ⟨t,final,k,hk,run,?_,header,result,splitRun⟩
  intro a ha hb
  have h₁ := x.layout.triples_end
  have h₂ := x.rounded_end_le_scratch
  have hs : a<x.layout.scratch := by omega
  exact (frame.data a ha (.inl hs)).trans (kept a (by omega) hb)

end Geometry
end LinearProgramming
end Optimization
end OAI
