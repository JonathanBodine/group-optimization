import Mathlib.Data.List.Basic
import Mathlib.Tactic

/-! Section 2.3. A bounded computation can be restarted without committing to hidden
costs across restarts. Internal moves and requests are separate small steps; the service
state persists between attempts. No decision tree or list of hidden cost assignments is
constructed by the computation. -/

namespace OAI
namespace Optimization
namespace LinearProgramming
namespace Recovery

variable {P : Type*} {Q : Type*} {S : Type*} {O : Type*} {W : Type*}

/-- The result of one request to the geometric label service. -/
inductive Reply (S : Type*) where
  | answer (value : Bool) (state : S)
  | restart (state : S)

abbrev Event (Q : Type*) := Q × Option Bool

/-- Reachability in the persistent service. A missing bit records an actual restart. -/
inductive ServicePath (serve : S → Q → Reply S) : S → List (Event Q) → S → Prop where
  | nil (s) : ServicePath serve s [] s
  | answer {s s' t q b log} : serve s q = .answer b s' → ServicePath serve s' log t →
      ServicePath serve s ((q, some b) :: log) t
  | restart {s s' t q log} : serve s q = .restart s' → ServicePath serve s' log t →
      ServicePath serve s ((q, none) :: log) t

theorem ServicePath.append {serve : S → Q → Reply S} {s t u : S} {log more : List (Event Q)}
    (a : ServicePath serve s log t) (b : ServicePath serve t more u) :
    ServicePath serve s (log ++ more) u := by
  induction a with
  | nil => exact b
  | answer h _ ih => exact .answer h (ih b)
  | restart h _ ih => exact .restart h (ih b)

def restartCount (log : List (Event Q)) : ℕ := (log.filter (fun e => e.2.isNone)).length

@[simp] theorem restartCount_nil : restartCount ([] : List (Event Q)) = 0 := rfl

@[simp] theorem restartCount_answer (q : Q) (b : Bool) (log : List (Event Q)) :
    restartCount ((q, some b) :: log) = restartCount log := by simp [restartCount]

@[simp] theorem restartCount_restart (q : Q) (log : List (Event Q)) :
    restartCount ((q, none) :: log) = restartCount log + 1 := by simp [restartCount]

@[simp] theorem restartCount_append (a b : List (Event Q)) :
    restartCount (a ++ b) = restartCount a + restartCount b := by simp [restartCount]

end Recovery
end LinearProgramming
end Optimization
end OAI
