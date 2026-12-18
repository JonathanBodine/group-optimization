import OAI.Optimization.LinearProgramming.Geometry.LabelResult
import OAI.Optimization.LinearProgramming.Geometry.LabelTheorem
import OAI.Optimization.LinearProgramming.Geometry.NamedRequests
import OAI.Optimization.LinearProgramming.Geometry.WirePredicates
import OAI.Optimization.LinearProgramming.Geometry.MinorQuery

/-! Canonical public nonzero-minor indices and the observed scalar packets provide
a matrix-independent account of agreement between assignments and a geometric query. -/
namespace OAI
namespace Optimization
namespace LinearProgramming
namespace Geometry

open RAM Contract OracleSpec Matrix Compression BorderBatch
open scoped Matrix

variable {r s n : ℕ}

private theorem namedAnswered (D : Matrix (Fin r) (Fin n) ℚ) (E : Matrix (Fin s) (Fin n) ℚ)
    (xs : List (PivotKey n × ℚ)) (valid : ∀ e ∈ xs, ∃ u, Canonical.checkedPrimalMinor D E e.1=some u) :
    NamedTraffic D E (PivotPrefixRAM.answeredHistory (keyPacket D E) xs []) := by
  intro w hw
  simp only [PivotPrefixRAM.answeredHistory,List.append_nil,List.mem_reverse,List.mem_map] at hw
  obtain ⟨e,he,rfl⟩ := hw
  obtain ⟨u,h⟩ := valid e he
  exact ⟨interfaceIndex D E u,by simp [keyPacket,h,packet],Or.inr ⟨e.2,rfl⟩⟩

/-- All successfully answered queries, and the final query on an interrupted execution,
are valid canonical requests. The paper's `r n` bound counts the final restart request. -/
theorem LabelRAM.Result.named_traffic {D : Matrix (Fin r) (Fin n) ℚ} (E : Matrix (Fin s) (Fin n) ℚ)
    {q : PriceGame.Query n} {m : Memory ℚ} {hist : Contract.History ℚ}
    (done : LabelRAM.Result (keyPacket D E) D q [] m hist) : NamedTraffic D E hist ∧ hist.length≤r*n := by
  cases done with
  | completed xs rows trace events status answer =>
    rw [events]
    refine ⟨namedAnswered D E xs (prefix_run_named D E q.prices le_rfl trace).1,?_⟩
    simpa [PivotPrefixRAM.answeredHistory,MinorQuery.restartCost] using trace.call_bound (pivotPrefix_bounded ..)
  | restarted xs k trace events status =>
    rw [events]
    have all := prefix_run_named D E q.prices le_rfl trace
    refine ⟨?_,?_⟩
    · intro w hw
      rcases List.mem_cons.mp hw with rfl|h
      · obtain ⟨u,hu⟩ := all.2
        exact ⟨interfaceIndex D E u,by simp [keyPacket,hu,packet],Or.inl rfl⟩
      · exact namedAnswered D E xs all.1 w h
    · simpa [PivotPrefixRAM.answeredHistory,MinorQuery.restartCost] using trace.call_bound (pivotPrefix_bounded ..)

/-- Extract the new canonical transcript even when a geometric call starts with an
arbitrary history inherited from its caller. -/
theorem LabelRAM.Result.fresh_traffic {D : Matrix (Fin r) (Fin n) ℚ} (E : Matrix (Fin s) (Fin n) ℚ)
    {q : PriceGame.Query n} {m : Memory ℚ} {before final : Contract.History ℚ}
    (done : LabelRAM.Result (keyPacket D E) D q before m final) :
    ∃ fresh, final=fresh++before ∧ NamedTraffic D E fresh ∧ fresh.length≤r*n := by
  have freshRun : ∃ fresh, final=fresh++before ∧ LabelRAM.Result (keyPacket D E) D q [] m fresh := by
    cases done with
    | completed xs rows requests history status output =>
      refine ⟨PivotPrefixRAM.answeredHistory (keyPacket D E) xs [],?_,.completed xs rows requests rfl status output⟩
      simpa only [PivotPrefixRAM.answeredHistory,List.append_nil] using history
    | restarted xs k requests history status =>
      refine ⟨(keyPacket D E k,[1])::PivotPrefixRAM.answeredHistory (keyPacket D E) xs [],?_,.restarted xs k requests rfl status⟩
      simpa only [PivotPrefixRAM.answeredHistory,List.append_nil,List.cons_append] using history
  obtain ⟨fresh,eq,run⟩ := freshRun
  exact ⟨fresh,eq,run.named_traffic E⟩

end Geometry
end LinearProgramming
end Optimization
end OAI
