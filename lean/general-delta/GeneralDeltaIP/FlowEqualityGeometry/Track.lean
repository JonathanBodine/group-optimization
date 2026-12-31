import GeneralDeltaIP.FlowEqualityGeometry.Trip

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Flow.Equality.Geometry

open Finset GainGraphs DirectedPaths
open scoped Classical

variable {V I G : Type} [AddCommGroup G] {f : I → Dart V} {γ : I → G}
    {R X : Finset V} {x y z : State V} {a b : G} {A B : Set V} {E F : Set I}
    {w h p l t n : ℕ}

/-- A nonempty trip whose physical edges may be used once each. The restriction
on sites concerns only vertices after the start. -/
structure Track (f : I → Dart V) (γ : I → G) (A : Set V)
    (x y : State V) (g : G) : Prop where
  last : y.1 ∈ A
  trip : Trip f γ (insert x.1 A) Set.univ x y g
  word : ∃ T : Finset I, (∑ i ∈ T,Values f i) = atom x - atom y ∧ (∑ i ∈ T,γ i) = g ∧
    ∀ i ∈ T, ∃ u v a b, (f i).Goes u v ∧ v.1 ∈ A ∧
      Trip f γ (insert x.1 A) Set.univ x u a ∧
      Trip f γ (insert x.1 A) Set.univ v y b ∧ a + γ i + b = g

namespace Track

variable {C : Set V}

theorem single (γ : I → G) {i} (e : (f i).Goes x y) (hy : y.1 ∈ A) :
    Track f γ A x y (γ i) := by
  refine ⟨hy,.single (.inl rfl) (.inr hy) (Set.mem_univ _) e,{i},?_,by simp,?_⟩
  · simpa [Values] using e.value
  intro j hj
  obtain rfl := mem_singleton.mp hj
  exact ⟨x,y,0,0,e,hy,.nil (.inl rfl),.nil (.inr hy),by simp⟩

theorem mono (t : Track f γ A x y a) (sub : A ⊆ B) : Track f γ B x y a := by
  have le : insert x.1 A ⊆ insert x.1 B := Set.insert_subset_insert sub
  obtain ⟨T,w,g,h⟩ := t.word
  refine ⟨sub t.last,t.trip.mono le le_rfl,T,w,g,fun i hi ↦ ?_⟩
  obtain ⟨u,v,c,d,e,mem,l,r,eq⟩ := h i hi
  exact ⟨u,v,c,d,e,sub mem,l.mono le le_rfl,r.mono le le_rfl,eq⟩

theorem within (t : Track f γ A x y a) (hx : x.1 ∈ B) (sub : A ⊆ B) :
    Trip f γ B Set.univ x y a := t.trip.mono (Set.insert_subset hx sub) le_rfl

theorem trans (s : Track f γ A x y a) (t : Track f γ B y z b)
    (dis : ∀ u ∈ insert x.1 A, u ∉ B) (left : A ⊆ C) (right : B ⊆ C) :
    Track f γ C x z (a+b) := by
  have le : insert x.1 A ⊆ insert x.1 C := Set.insert_subset_insert left
  have ge : insert y.1 B ⊆ insert x.1 C :=
    Set.insert_subset (.inr (left s.last)) (fun _ h ↦ .inr (right h))
  have l := s.trip.mono le le_rfl
  have r := t.trip.mono ge le_rfl
  obtain ⟨T,w,g,h⟩ := s.word
  obtain ⟨U,w',g',h'⟩ := t.word
  have apart : Disjoint T U := by
    apply disjoint_left.mpr
    intro i hi hi'
    obtain ⟨u,v,_,_,e,mem,p,_⟩ := h i hi
    obtain ⟨u',v',_,_,e',mem',_⟩ := h' i hi'
    apply dis v'.1 _ mem'
    have a := p.last
    rcases e with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> rcases e' with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact .inr mem
    · exact a
    · exact a
    exact .inr mem
  refine ⟨right t.last,l.trans r,T ∪ U,?_,by rw [sum_union apart,g,g'],fun i hi ↦ ?_⟩
  · rw [sum_union apart,w,w']; abel
  rcases mem_union.mp hi with hi|hi
  · obtain ⟨u,v,c,d,e,mem,p,q,eq⟩ := h i hi
    exact ⟨u,v,c,_,e,left mem,p.mono le le_rfl,(q.mono le le_rfl).trans r,
      by rw [← add_assoc,eq]⟩
  obtain ⟨u,v,c,d,e,mem,p,q,eq⟩ := h' i hi
  exact ⟨u,v,_,d,e,right mem,l.trans (p.mono ge le_rfl),q.mono ge le_rfl,
    by rw [← eq]; abel⟩

open Relation

abbrev Direct (f : I → Dart V) (S : Set (State V)) :=
  ReflTransGen (fun x y ↦ (directed f).Adj x y ∧ y ∈ S)

private theorem erase {S : Set (State V)} (p : Direct f S x y) :
    Direct f (S \ {x}) x y := by
  induction p with
  | refl => exact .refl
  | @tail u v _ e ih =>
    by_cases eq : v = x
    · subst v; exact .refl
    exact ih.tail ⟨e.1,e.2,eq⟩

theorem of_direct {x : State V} (γ : I → G) {S : Set (State V)}
    (fin : S.Finite) (inj : Set.InjOn Prod.fst S) (start : x.1 ∉ Prod.fst '' S) (finish : y ∈ S)
    (p : Direct f S x y) : ∃ a, Track f γ (Prod.fst '' S) x y a := by
  rcases p.cases_head with eq|⟨u,⟨⟨i,e⟩,hu⟩,rest⟩
  · exact (start ⟨_,finish,congrArg Prod.fst eq.symm⟩).elim
  by_cases eq : u = y
  · subst u; exact ⟨_,single γ e ⟨_,hu,rfl⟩⟩
  have sub : S \ {u} ⊆ S := Set.sdiff_subset
  have safe : u.1 ∉ Prod.fst '' (S \ {u}) := by
    rintro ⟨v,hv,same⟩
    exact hv.2 (inj hv.1 hu same)
  obtain ⟨b,q⟩ := of_direct γ (fin.subset sub) (inj.mono sub) safe ⟨finish,Ne.symm eq⟩ (erase rest)
  have step := single γ e (Set.mem_singleton u.1)
  exact ⟨_,step.trans q (by
    rintro v (rfl|hv) hit
    · exact start (Set.image_mono sub hit)
    obtain rfl := Set.mem_singleton_iff.mp hv
    exact safe hit) (Set.singleton_subset_iff.mpr ⟨_,hu,rfl⟩) (Set.image_mono sub)⟩
termination_by S.ncard
decreasing_by
  exact Set.ncard_lt_ncard (s := S \ {u}) (t := S) ⟨sub,fun h ↦ (h hu).2 rfl⟩ fin

end Track

end GroupOptimization.GeneralDeltaIP.Flow.Equality.Geometry
