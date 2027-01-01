import GeneralDeltaIP.AstraWalks.Alternation
import GeneralDeltaChallenges.AstraWalksSpecial

/-! # A marked transition in a compressed walk -/

noncomputable section
namespace GroupOptimization.GeneralDeltaIP.AstraWalks.Ports
open GeneralDeltaIP.Flow Signs DirectedPaths Finset Relation
open scoped Classical

variable {V I P : Type} {f : I → Dart V} {p : P → State V}
  {x y z : Node I P} {s : State V} {a b : Place V I P}
  {L : List (Node I P)} {W : List (Place V I P)} {i j : P}

open Equality Wick Pairings Matrix
variable {G : Type} [AddCommGroup G] {γ : Node I P → G} {χ : AddChar G ℂ}
open Rational
variable {O : Finset (I ⊕ P)}

theorem walkOf (h : ReflTransGen (steps f p).Adj x y) :
    ∃ W, fromTo (walkGraph f p) (.inl x) (.inl y) W := by
  obtain ⟨L,n,c,a,b⟩ := List.exists_isChain_ne_nil_of_relationReflTransGen h
  exact ⟨_,(up (f := f) (p := p) (L := L)
    ⟨(List.head?_eq_some_head n).trans (congrArg some a),
      (List.getLast?_eq_some_getLast n).trans (congrArg some b),c⟩).1⟩

theorem throughArc {u v : Node I P} (a : ReflTransGen (steps f p).Adj x u)
    (b : ReflTransGen (steps f p).Adj (mate v) y) (t : (steps f p).Adj u (mate v)) :
    ∃ W, fromTo (walkGraph f p) (.inl x) (.inl y) W ∧
      ∃ s, [.inl u,.inr s,.inl (mate v)] <:+: W := by
  obtain ⟨L,n,c,l,r⟩ := List.exists_isChain_ne_nil_of_relationReflTransGen a
  obtain ⟨M,m,d,g,h⟩ := List.exists_isChain_ne_nil_of_relationReflTransGen b
  have z : fromTo (steps f p) x y (L ++ M) := by
    refine ⟨?_,?_,List.isChain_append.mpr ⟨c,d,?_⟩⟩
    · simp [List.head?_append,List.head?_eq_some_head n,l]
    · simp [List.getLast?_append,List.getLast?_eq_some_getLast m,h]
    simp [List.getLast?_eq_some_getLast n,List.head?_eq_some_head m,r,g]
    exact t
  have sub : [u,mate v] <:+: L ++ M := by
    refine ⟨L.dropLast,M.tail,?_⟩
    rw [← r,← g,List.append_assoc,List.cons_append,List.singleton_append,
      List.cons_head_tail,← List.singleton_append,← List.append_assoc,List.dropLast_append_getLast]
  exact ⟨_,(up z).1,(turns z.2.2).mp sub⟩

variable [Fintype I] [Fintype P]

theorem throughLink (e : Transition f p)
    (h : ReflTransGen (steps f p).Adj x e.val.1 ∧
        ReflTransGen (steps f p).Adj (mate e.val.2) y ∨
      ReflTransGen (steps f p).Adj x e.val.2 ∧
        ReflTransGen (steps f p).Adj (mate e.val.1) y) : Through f p x y e := by
  rcases h with ⟨a,b⟩|⟨a,b⟩
  · obtain ⟨W,t,s,u⟩ := throughArc a b
      (chosen_step (S := univ) ⟨e,mem_univ _,.inl ⟨rfl,mate_twice _⟩⟩)
    exact ⟨W,t,s,.inl u⟩
  obtain ⟨W,t,s,u⟩ := throughArc a b
    (chosen_step (S := univ) ⟨e,mem_univ _,.inr ⟨rfl,mate_twice _⟩⟩)
  exact ⟨W,t,s,.inr u⟩

end GroupOptimization.GeneralDeltaIP.AstraWalks.Ports
