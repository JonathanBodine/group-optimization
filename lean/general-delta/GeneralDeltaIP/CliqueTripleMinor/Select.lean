import GeneralDeltaChallenges.CliqueForest
import Mathlib.Combinatorics.Pigeonhole

/-! # Restricting a doubled matching to a common choice -/

namespace GroupOptimization.GeneralDeltaIP.Clique

open Relations Finset Function

namespace TripleMinor

variable {E : Type} {m n k : ℕ}

/-- Restrict the two shores and both copies of the matching by the same embedding. -/
def links (f : Fin n ↪ Fin m) : Link n → Link m :=
  Sum.map (Prod.map f f) f

theorem smaller {U : Space E} {h : Link m → Bits (Fin k)}
    (list : GraphList U src dst h) (f : Fin n ↪ Fin m) :
    GraphList U src dst (h ∘ links f) := by
  let v : Node n → Node m := Prod.map f id
  have inj : Injective v := by
    rintro ⟨i,b⟩ ⟨j,c⟩ eq
    have same : b = c := congrArg (fun x : Node m ↦ x.2) eq
    exact Prod.ext (f.injective (congrArg Prod.fst eq)) same
  have left (j : Link n) : src (links f j) = v (src j) := by cases j <;> rfl
  have right (j : Link n) : dst (links f j) = v (dst j) := by cases j <;> rfl
  obtain ⟨q,read,make⟩ := list
  refine ⟨q ∘ links f,?_,?_⟩
  · intro x hx
    obtain ⟨p,u,val⟩ := read x hx
    exact ⟨p ∘ v,u,fun j ↦ by simpa only [left,right,comp_apply] using val (links f j)⟩
  intro p u
  obtain ⟨x,hx,val⟩ := make (extend v p 0) u
  exact ⟨x,hx,fun j ↦ by simpa only [left,right,inj.extend_apply,comp_apply] using val (links f j)⟩

end TripleMinor

theorem selectDoubles : SelectDoubles := by
  intro E _ k n U h lists differ
  choose t ht using differ
  have size : (univ : Finset (Fin 3)).card * n ≤ (univ : Finset (Fin (3*n))).card := by
    simp
  obtain ⟨a,_,large⟩ := exists_le_card_fiber_of_mul_le_card_of_maps_to
    (f := t) (fun _ _ ↦ mem_univ _) univ_nonempty size
  obtain ⟨S,sub,num⟩ := exists_subset_card_eq large
  let f := S.orderEmbOfFin num
  refine ⟨a,_,TripleMinor.smaller (lists a) f.toEmbedding,?_⟩
  intro i
  have eq : t (f i) = a := (mem_filter.mp (sub (S.orderEmbOfFin_mem num i))).2
  exact eq ▸ ht (f i)

end GroupOptimization.GeneralDeltaIP.Clique
