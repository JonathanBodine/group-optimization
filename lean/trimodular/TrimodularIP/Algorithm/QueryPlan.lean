import TrimodularIP.Algorithm.Bisect

/-!
# Counting adaptive threshold queries in the proof of Theorem 3.6

An internal node asks one question before choosing its continuation. The
depth counts the worst branch, even for provisional or inconsistent replies.
This mathematical count is separate from the machine's external oracle count.
-/

namespace GroupOptimization.TrimodularIP.UnitBox

inductive QueryPlan (Q A : Type) where
  | done (result : A)
  | ask (question : Q) (next : Bool → QueryPlan Q A)

namespace QueryPlan

variable {Q P A B : Type}

/-- Evaluate a binary decision tree using the given answers. -/
def run : QueryPlan Q A → (Q → Bool) → A
  | .done a, _ => a
  | .ask q k, oracle => (k (oracle q)).run oracle

def depth : QueryPlan Q A → ℕ
  | .done _ => 0
  | .ask _ k => max (k false).depth (k true).depth + 1

/-- Relabel questions and replace each leaf by a continuation. -/
def chain (p : QueryPlan Q A) (label : Q → P) (next : A → QueryPlan P B) :
    QueryPlan P B :=
  match p with
  | .done a => next a
  | .ask q k => .ask (label q) fun b ↦ (k b).chain label next

theorem run_chain (p : QueryPlan Q A) (label : Q → P) (next : A → QueryPlan P B)
    (answer : P → Bool) :
    (p.chain label next).run answer = (next (p.run (fun q ↦ answer (label q)))).run answer := by
  induction p with
  | done => rfl
  | ask q k ih => exact ih (answer (label q))

theorem depth_chain (p : QueryPlan Q A) (label : Q → P) (next : A → QueryPlan P B)
    {m : ℕ} (h : ∀ a, (next a).depth ≤ m) :
    (p.chain label next).depth ≤ p.depth + m := by
  induction p with
  | done a => simpa only [chain, depth, zero_add] using h a
  | ask q k ih =>
    rw [chain, depth, depth]
    have hf := ih false
    have ht := ih true
    omega

end QueryPlan
end GroupOptimization.TrimodularIP.UnitBox
