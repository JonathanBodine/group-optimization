import GeneralDeltaIP.AstraWalks.Compress

/-! # Turning at a transition and reaching both nodes -/

noncomputable section
namespace GroupOptimization.GeneralDeltaIP.AstraWalks.Ports
open GeneralDeltaIP.Flow Signs DirectedPaths Finset Relation
open scoped Classical

variable {V I P : Type} {f : I → Dart V} {p : P → State V}
  {x y z : Node I P} {s : State V} {a b : Place V I P}
  {L : List (Node I P)} {W : List (Place V I P)} {i j : P}

private theorem split_infix {U : Type} {x : U} {L M : List U} :
    L <:+: x :: M ↔ L <+: x :: M ∨ L <:+: M := by
  constructor
  · rintro ⟨_|⟨a,R⟩,T,h⟩
    · exact .inl ⟨T,h⟩
    exact .inr ⟨R,T,(List.cons.inj h).2⟩
  rintro (⟨T,e⟩|⟨R,T,e⟩)
  · exact ⟨[],T,e⟩
  exact ⟨x::R,T,congrArg (List.cons x) e⟩

private theorem pair {U : Type} {x y u v : U} {L : List U} :
    [x,y] <:+: u :: v :: L ↔ x = u ∧ y = v ∨ [x,y] <:+: v :: L := by
  rw [split_infix]
  simp [List.IsPrefix]

private theorem trip {u : State V} {t : Node I P} :
    [.inl x,.inr s,.inl y] <:+: .inl z :: .inr u :: .inl t :: W ↔
    x = z ∧ s = u ∧ y = t ∨ [.inl x,.inr s,.inl y] <:+: .inl t :: W := by
  rw [split_infix,split_infix]
  simp [List.IsPrefix]

private theorem alone {U : Type} {u x y : U} {L : List U} :
    ¬ x :: y :: L <:+: [u] := by
  intro h
  have := h.length_le
  simp at this

theorem visits (c : L.IsChain (steps f p).Adj) :
    Sum.inr s ∈ expand f p L ↔ ∃ x y, [x,y] <:+: L ∧ spot f p x = some (mate s) := by
  cases L with
  | nil => simp [expand,List.IsInfix]
  | cons z L =>
    induction L generalizing z with
    | nil => simp [expand,alone]
    | cons t L ih =>
      obtain ⟨⟨u,a,_⟩,d⟩ := List.isChain_cons_cons.mp c
      rw [arc_open a]
      simp only [List.mem_cons,Sum.inr.injEq,reduceCtorEq,false_or,ih t d,pair]
      have uniq : spot f p z = some (mate s) ↔ s = u := by
        rw [a,Option.some.injEq]
        exact ⟨fun e ↦ by simpa [mate_twice] using congrArg mate e.symm,fun e ↦ by rw [e]⟩
      grind

theorem turns (c : L.IsChain (steps f p).Adj) :
    [x,y] <:+: L ↔ ∃ s, [.inl x,.inr s,.inl y] <:+: expand f p L := by
  cases L with
  | nil => simp [expand,List.IsInfix]
  | cons z L =>
    induction L generalizing z with
    | nil => simp [expand,alone]
    | cons t L ih =>
      obtain ⟨⟨u,a,_⟩,d⟩ := List.isChain_cons_cons.mp c
      obtain ⟨W,e⟩ := unfold_cons f p t L
      rw [pair,ih t d,arc_open a,e]
      simp only [trip]
      grind

theorem dictionary : Dictionary := by
  intro V I P f p i j
  refine ⟨fun W h ↦ ⟨(down h).1,(down h).2,revRoute h⟩,?_⟩
  intro L h W
  obtain ⟨m,e⟩ := up h
  have d : route f p j i (reverse W) := revRoute m
  refine ⟨m,e,?_,?_,fun _ ↦ visits h.2.2,fun _ _ ↦ turns h.2.2,?_⟩
  · rw [← (down d).2,rev_trace]
    change trace W = L at e
    rw [e]
  · intro x
    exact in_node.trans (by rw [show trace W = L from e])
  intro x hx
  have u : Sum.inl x ∈ W := in_node.mpr (by rwa [show trace W = L from e])
  have v : Sum.inl (mate x) ∈ reverse W := List.mem_map.mpr
    ⟨_,List.mem_reverse.mpr u,rfl⟩
  exact ⟨⟨i,via m.1 m.2.2 u⟩,⟨j,via d.1 d.2.2 v⟩⟩

theorem basics : Basics := by
  refine ⟨arcFacts,dictionary,?_⟩
  rintro V I P f p x ⟨i,m⟩
  have e := back m
  change ReflTransGen (walkGraph f p).Adj (.inl (mate (mate x))) (.inl (leaf i)) at e
  rw [mate_twice] at e
  exact ⟨i,e⟩
end GroupOptimization.GeneralDeltaIP.AstraWalks.Ports
