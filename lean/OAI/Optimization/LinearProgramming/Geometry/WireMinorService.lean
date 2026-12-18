import OAI.Optimization.LinearProgramming.Geometry.WirePredicates
import OAI.Optimization.LinearProgramming.Geometry.BorderServiceRuns

/-! Converting actual physical packets into the chronological typed history consumed
by the independently specified persistent online-compression machine. -/
namespace OAI
namespace Optimization
namespace LinearProgramming
namespace Geometry

open RAM Contract OracleSpec BorderBatch

variable {r s n : ℕ} {D : Matrix (Fin r) (Fin n) ℚ} {E : Matrix (Fin s) (Fin n) ℚ}

/-- Each legal physical history admits a sequence of named service requests and their
actual optional answers. Reversal accounts for the RAM's newest-first history. -/
theorem NamedTraffic.events {hist : Contract.History ℚ} (traffic : NamedTraffic D E hist) :
    ∃ es : List (MinorLog.Index D E × Option ℚ), hist=wireHistory es := by
  induction hist with
  | nil => exact ⟨[],rfl⟩
  | cons w tail ih =>
    obtain ⟨es,he⟩ := ih (fun t ht => traffic t (List.mem_cons_of_mem _ ht))
    obtain ⟨u,hu,replyForm⟩ := traffic w List.mem_cons_self
    have existsAns : ∃ ans : Option ℚ, w.2=reply ans := by
      rcases replyForm with stop|⟨v,valid⟩
      · exact ⟨none,stop⟩
      · exact ⟨some v,valid⟩
    obtain ⟨ans,ha⟩ := existsAns
    refine ⟨es++[(u,ans)],?_⟩
    rw [wireHistory_snoc,←he]
    exact congrArg (fun b => b::tail) (Prod.ext hu ha)

/-- A success-only scalar exchange specifies numeric answers for a chronological
list of sealed minor requests. -/
theorem NamedTraffic.answered_events {hist : Contract.History ℚ} (traffic : NamedTraffic D E hist)
    (success : ∀ w ∈ hist, ∃ v, w.2=[0,v]) :
    ∃ es : List (MinorLog.Index D E × ℚ), hist=wireHistory (es.map (fun e => (e.1,some e.2))) := by
  induction hist with
  | nil => exact ⟨[],rfl⟩
  | cons w tail ih =>
    obtain ⟨es,he⟩ := ih (fun t ht => traffic t (List.mem_cons_of_mem _ ht))
      (fun t ht => success t (List.mem_cons_of_mem _ ht))
    obtain ⟨u,hu,_⟩ := traffic w List.mem_cons_self
    obtain ⟨v,hv⟩ := success w List.mem_cons_self
    refine ⟨es++[(u,v)],?_⟩
    simp only [List.map_append,List.map_cons,List.map_nil,wireHistory_snoc,←he]
    exact congrArg (fun b => b::tail) (Prod.ext hu hv)

end Geometry
end LinearProgramming
end Optimization
end OAI
