import GeneralDeltaIP.AstraWalks.ArcFacts

/-! # Passing between node walks and alternating walks -/

noncomputable section
namespace GroupOptimization.GeneralDeltaIP.AstraWalks.Ports
open GeneralDeltaIP.Flow Signs DirectedPaths Finset Relation
open scoped Classical

variable {V I P : Type} {f : I → Dart V} {p : P → State V}
  {x y z : Node I P} {s : State V} {a b : Place V I P}
  {L : List (Node I P)} {W : List (Place V I P)} {i j : P}

theorem arc_open (h : spot f p x = some (mate s)) :
    expand f p (x :: y :: L) = .inl x :: .inr s :: expand f p (y :: L) := by
  simp [expand,h,mate_twice]

theorem unfold_head : (expand f p (x :: L)).head? = some (.inl x) := by
  cases L <;> simp [expand]

theorem unfold_cons (f : I → Dart V) (p : P → State V) (x : Node I P) (L : List (Node I P)) :
    ∃ W, expand f p (x :: L) = .inl x :: W := by
  cases L <;> simp [expand]

theorem up (h : fromTo (steps f p) x y L) :
    fromTo (walkGraph f p) (.inl x) (.inl y) (expand f p L) ∧ trace (expand f p L) = L := by
  obtain ⟨a,b,c⟩ := h
  cases L with
  | nil => simp at a
  | cons z L =>
    obtain rfl : z = x := Option.some.inj a
    induction L generalizing z with
    | nil =>
      obtain rfl : z = y := Option.some.inj b
      simp [fromTo,expand,trace]
    | cons t L ih =>
      obtain ⟨⟨s,r,u⟩,v⟩ := List.isChain_cons_cons.mp c
      obtain ⟨⟨_,e,d⟩,k⟩ := ih (z := t) (by simpa using b) v rfl
      obtain ⟨W,w⟩ := unfold_cons f p t L
      rw [w] at e d k
      rw [arc_open r,w]
      refine ⟨⟨rfl,by simpa using e,List.isChain_cons_cons.mpr
        ⟨r,List.isChain_cons_cons.mpr ⟨u,d⟩⟩⟩,?_⟩
      exact congrArg (List.cons z) k

theorem down {x : Node I P} {W : List (Place V I P)} (h : fromTo (walkGraph f p) (.inl x) (.inl y) W) :
    fromTo (steps f p) x y (trace W) ∧ expand f p (trace W) = W := by
  obtain ⟨a,b,c⟩ := h
  match hw : W with
  | [] => simp at a
  | [u] =>
    obtain rfl : u = .inl x := Option.some.inj a
    have e : x = y := Sum.inl.inj (Option.some.inj b)
    simp [fromTo,trace,expand,e]
  | [u,v] =>
    obtain rfl : u = .inl x := Option.some.inj a
    obtain rfl : v = .inl y := Option.some.inj b
    exact False.elim (List.isChain_cons_cons.mp c).1
  | u :: v :: w :: W =>
    obtain rfl : u = .inl x := Option.some.inj a
    obtain ⟨r,c⟩ := List.isChain_cons_cons.mp c
    obtain ⟨t,c'⟩ := List.isChain_cons_cons.mp c
    cases v with
    | inl => exact False.elim r
    | inr s =>
      cases w with
      | inr => exact False.elim t
      | inl z =>
        obtain ⟨⟨_,m,n⟩,e⟩ := down (x := z) (W := .inl z :: W) ⟨rfl,by simpa using b,c'⟩
        change fromTo _ _ _ (x :: z :: trace W) ∧ expand _ _ (x :: z :: trace W) = _
        exact ⟨⟨rfl,by change (z :: trace W).getLast? = _; exact m,
          List.isChain_cons_cons.mpr ⟨⟨s,r,t⟩,n⟩⟩,
          (arc_open (x := x) (y := z) (L := trace W) (s := s) r).trans
            (congrArg (fun L ↦ Sum.inl x :: Sum.inr s :: L) e)⟩
termination_by W.length
decreasing_by simp [hw]

theorem in_node : Sum.inl x ∈ W ↔ x ∈ trace W := by
  induction W with
  | nil => simp [trace]
  | cons a W ih =>
    cases a <;> simp [trace] at ih ⊢

theorem rev_trace : trace (reverse W) = (trace W).reverse.map mate := by
  have h (L : List (Place V I P)) : trace (L.map Signs.flip) = (trace L).map mate := by
    induction L with
    | nil => rfl
    | cons a L ih =>
      cases a with
      | inl x => exact congrArg (List.cons (mate x)) ih
      | inr => exact ih
  rw [reverse,h]
  simp [trace]

theorem via {U : Type} {D : Digraph U} {x y : U} {L : List U}
    (l : L.head? = some x) (c : L.IsChain D.Adj) (m : y ∈ L) :
    ReflTransGen D.Adj x y := by
  induction L generalizing x with
  | nil => simp at m
  | cons z L ih =>
    obtain rfl : z = x := Option.some.inj l
    rcases List.mem_cons.mp m with rfl|n
    · exact .refl
    cases L with
    | nil => simp at n
    | cons u L =>
      obtain ⟨b,d⟩ := List.isChain_cons_cons.mp c
      exact .head b (ih rfl d n)

end GroupOptimization.GeneralDeltaIP.AstraWalks.Ports
