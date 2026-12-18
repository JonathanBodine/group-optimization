import OAI.Optimization.LinearProgramming.PriceGame.Computation

/-! Total oracle communication in a finite computation, including inconsistent transcripts. -/

namespace OAI
namespace Optimization
namespace LinearProgramming
namespace PriceGame
namespace Computation

universe u v

variable {N : ℕ} {α : Type u} {β : Type v}

/-- Uniform bound on every query at every node. -/
def AllQueries (P : Query N → Prop) : Computation N α → Prop
  | .pure _ => True
  | .ask q rest => P q ∧ ∀ reply, AllQueries P (rest reply)

theorem allQueries_bind (P : Query N → Prop) {p : Computation N α} {f : α → Computation N β}
    (hp : AllQueries P p) (hf : ∀ a, AllQueries P (f a)) : AllQueries P (p.bind f) := by
  induction p with
  | pure a => exact hf a
  | ask q rest ih => exact ⟨hp.1, fun b => ih b (hp.2 b)⟩

theorem allQueries_map (P : Query N → Prop) {p : Computation N α} (hp : AllQueries P p) (f : α → β) :
    AllQueries P (p.map f) := allQueries_bind P hp (fun _ => True.intro)

theorem allQueries_traverse (P : Query N → Prop) (f : α → Computation N β) {xs : List α}
    (hf : ∀ a ∈ xs, AllQueries P (f a)) : AllQueries P (traverse f xs) := by
  induction xs with
  | nil => exact True.intro
  | cons a as ih =>
    apply allQueries_bind P (hf a List.mem_cons_self)
    intro b
    exact allQueries_map P (ih (fun x hx => hf x (List.mem_cons_of_mem a hx))) (b :: ·)

end Computation
end PriceGame
end LinearProgramming
end Optimization
end OAI
