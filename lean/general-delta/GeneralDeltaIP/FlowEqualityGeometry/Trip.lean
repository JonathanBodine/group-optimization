import GeneralDeltaChallenges.FlowEqualityPorts
import GeneralDeltaIP.FlowEquality.Hubs
import GeneralDeltaIP.Connections.Results

/-! # Routing with physical vertex and edge restrictions -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Flow.Equality.Geometry

open PackingTransversals WallAccess Critical BrambleWall Packing Finset GainGraphs DirectedPaths
open scoped Classical

variable {V I G : Type} [AddCommGroup G] {f : I → Dart V} {γ : I → G}
    {R X : Finset V} {x y z : State V} {a b : G} {A B : Set V} {E F : Set I}
    {w h p l t n : ℕ}


inductive Trip (f : I → Dart V) (γ : I → G) (A : Set V) (E : Set I) :
    State V → State V → G → Prop
  | nil {x : State V} (mem : x.1 ∈ A) : Trip f γ A E x x 0
  | head {x y z : State V} {g : G} (mem : x.1 ∈ A) {i : I} (edge : i ∈ E) (go : (f i).Goes x y)
      (rest : Trip f γ A E y z g) : Trip f γ A E x z (γ i + g)

namespace Trip

theorem first (h : Trip f γ A E x y a) : x.1 ∈ A := by
  cases h <;> assumption

theorem last (h : Trip f γ A E x y a) : y.1 ∈ A := by
  induction h <;> assumption

theorem mono (h : Trip f γ A E x y a) (sub : A ⊆ B) (inc : E ⊆ F) : Trip f γ B F x y a := by
  induction h with
  | nil hx => exact .nil (sub hx)
  | head hx hi go _ ih => exact .head (sub hx) (inc hi) go ih

theorem single {i : I} (hx : x.1 ∈ A) (hy : y.1 ∈ A)
    (hi : i ∈ E) (go : (f i).Goes x y) : Trip f γ A E x y (γ i) := by
  simpa using Trip.head (γ := γ) hx hi go (.nil hy)

theorem trans (h : Trip f γ A E x y a) (k : Trip f γ A E y z b) :
    Trip f γ A E x z (a+b) := by
  induction h with
  | nil => simpa
  | head hx hi go _ ih => rw [add_assoc]; exact Trip.head hx hi go (ih k)

theorem flip (h : Trip f γ A E x y a) : Trip f γ A E (mate y) (mate x) a := by
  induction h with
  | nil hx => exact .nil hx
  | @head x y z g hx i hi go rest ih =>
    have back : (f i).Goes (mate y) (mate x) := by
      rcases go with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · exact Or.inr ⟨rfl,rfl⟩
      exact Or.inl ⟨mate_twice _,mate_twice _⟩
    rw [add_comm]
    exact ih.trans (.single rest.first hx hi back)

theorem connect (h : Trip f γ A E x y a) : Connect f A x y := by
  induction h with
  | nil hx => exact .refl _ hx
  | @head _ _ _ _ hx i _ go _ ih => exact ⟨hx,ih.2.head ⟨⟨i,go⟩,ih.1⟩⟩

theorem exists_gain (γ : I → G) (h : Connect f A x y) :
    ∃ g, Trip f γ A Set.univ x y g := by
  obtain ⟨hx,p⟩ := h
  induction p with
  | refl => exact ⟨_,.nil hx⟩
  | tail _ h ih =>
    obtain ⟨⟨i,e⟩,hy⟩ := h
    obtain ⟨g,t⟩ := ih
    exact ⟨_,t.trans (.single t.last hy (Set.mem_univ _) e)⟩

theorem walk (h : Trip f γ A E x y a) :
    ∃ W : Walk (gainLift f γ), W.start = x ∧ W.finish = y ∧ W.gain = a ∧
      ∀ u ∈ W.verts, u.1 ∈ A := by
  induction h with
  | nil hx => exact ⟨⟨_,_,[],rfl⟩,rfl,rfl,by simp [Walk.gain],by simpa [Walk.verts]⟩
  | @head x y z g hx i _ go _ ih =>
    obtain ⟨W,rfl,rfl,rfl,mem⟩ := ih
    obtain ⟨d,tail,head⟩ : ∃ d, (gainLift f γ).tail (i,d) = x ∧
        (gainLift f γ).head (i,d) = W.start := by
      rcases go with ⟨e,h⟩|⟨e,h⟩
      · exact ⟨true,e.symm,h.symm⟩
      exact ⟨false,e.symm,h.symm⟩
    refine ⟨⟨_,_,(i,d)::W.arcs,tail,head.symm ▸ W.follows⟩,rfl,rfl,rfl,?_⟩
    simpa only [Walk.verts,List.map_cons,head,List.forall_mem_cons] using
      (show x.1 ∈ A ∧ ∀ u ∈ W.verts, u.1 ∈ A from ⟨hx,mem⟩)

theorem hub {S : Finset (State V)} (T : Hub f R S) (γ : I → G) (hx : x ∈ S) (hy : y ∈ S) :
    ∃ g, Trip f γ (↑R) Set.univ x y g := by
  obtain ⟨P,hx',hy',m⟩ := T.strong.2 x hx y hy
  rw [← hx',← hy']
  exact exists_gain γ (connect_of_walk P.toDirWalk fun u hu ↦ T.sub (mem_image_of_mem _ (m u hu)))

theorem cycle (C : SimpleCycle (gainLift f γ)) (h : sites C.verts ⊆ R) :
    ∃ x : State V, x.1 ∈ sites C.verts ∧ Trip f γ (↑R) Set.univ x x C.gain := by
  have endMem : C.finish.1 ∈ sites C.verts :=
    mem_image_of_mem _ ((cycle_visit C).mp (finish_mem_verts C.toWalk))
  have aux {L : List (I × Bool)} {v} (walk : Follows (gainLift f γ) v L C.finish)
      (sub : ∀ e ∈ L, e ∈ C.arcs) :
      Trip f γ (↑R) Set.univ v C.finish (L.map (gainLift f γ).gain).sum := by
    induction L generalizing v with
    | nil =>
      obtain rfl : v = C.finish := walk
      exact .nil (h endMem)
    | cons e L ih =>
      obtain ⟨rfl,p⟩ := walk
      have he := sub e (List.mem_cons_self ..)
      have mem := h (mem_image_of_mem Prod.fst ((cycle_visit C).mp (tail_mem_verts C.toWalk he)))
      apply Trip.head (y := (gainLift f γ).head e) mem (i := e.1) (Set.mem_univ _)
      · rcases e with ⟨i,_|_⟩
        · exact Or.inr ⟨rfl,rfl⟩
        exact Or.inl ⟨rfl,rfl⟩
      exact ih p (fun e he ↦ sub e (List.mem_cons_of_mem _ he))
  exact ⟨C.finish,endMem,C.closed.symm ▸ (aux C.follows fun _ h ↦ h)⟩

end Trip

end GroupOptimization.GeneralDeltaIP.Flow.Equality.Geometry
