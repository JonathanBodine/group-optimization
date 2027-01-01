import GeneralDeltaChallenges.AstraWalksJourney
import GeneralDeltaIP.AstraWalks.Drum

/-! # Composition, lifting and projection of labelled walks -/
noncomputable section
namespace GroupOptimization.GeneralDeltaIP.AstraWalks.Returns
open GeneralDeltaIP.Flow GainGraphs Finset Marks DirectedPaths FenceClosure Orbits
open scoped Classical

variable {V I G : Type} {f : I → Dart V} {γ δ : I → G} {X R : Finset V} {S : Finset I}
  {x y z : State V} {T : Finset (State V)} {i : I} {φ : State V → G}
  {Ω : Finset V → Finset (State V)} {D : Digraph (State V)} {r w n m b p : ℕ}


open Atoms
variable {a d e j : Cell r w} {h : a.Next d} {k : e.Next j} {F : Mosaic D r w}
  {s l q : ℕ} {A B : Set V} {C : Set (Cell r w)}

variable [AddCommGroup G] {E : Set I} {g g' : G}


namespace Journey

theorem start (h : Journey f γ E A x y g) : x.1 ∈ A := by
  induction h with
  | here h => exact h
  | move _ _ _ _ ih => exact ih

theorem finish (h : Journey f γ E A x y g) : y.1 ∈ A := by
  cases h with
  | here h => exact h
  | move _ _ _ h => exact h

theorem trans (h : Journey f γ E A x y g) (p : Journey f γ E A y z g') :
    Journey f γ E A x z (g+g') := by
  induction p with
  | here _ => simpa using h
  | move _ m n z ih => rw [← add_assoc]; exact .move ih m n z

theorem single (h : x.1 ∈ A) (e : i ∈ E) (k : (f i).Goes x y) (m : y.1 ∈ A) :
    Journey f γ E A x y (γ i) := by
  simpa using move (γ := γ) (.here _ h) e k m

theorem rev (h : Journey f γ E A x y g) : Journey f γ E A (mate y) (mate x) g := by
  induction h with
  | here h => exact .here _ h
  | @move t y _ _ p m n z ih =>
    rw [add_comm]
    exact (single (x := mate y) (y := mate t) (γ := γ) z m (Trails.backwards n) p.finish).trans ih

theorem project (h : Journey f γ E A x y g) : Crawl (directed f) A x y := by
  induction h with
  | here h => exact .refl h
  | move _ _ n z ih => exact ⟨ih.1,ih.2.tail ⟨⟨_,n⟩,z⟩⟩

end Journey

theorem Crawl.gain (h : Crawl (directed f) A x y) (γ : I → G) :
    ∃ g, Journey f γ Set.univ A x y g := by
  obtain ⟨s,h⟩ := h
  induction h with
  | refl => exact ⟨_,.here x s⟩
  | tail _ p ih =>
    obtain ⟨⟨i,g⟩,m⟩ := p
    obtain ⟨_,q⟩ := ih
    exact ⟨_,.move q (Set.mem_univ _) g m⟩

abbrev Above (V G : Type) := State V × G

def cover (f : I → Dart V) (γ : I → G) : Digraph (Above V G) :=
  ⟨fun x y ↦ ∃ i, (f i).Goes x.1 y.1 ∧ x.2 + γ i = y.2⟩

def Avoid {H : Type} (D : Digraph H) (P : H → Prop) (x y : H) :=
  P x ∧ Relation.ReflTransGen (fun a b ↦ D.Adj a b ∧ P b) x y

theorem Journey.lift (h : Journey f γ Set.univ A x y g) (t : G) :
    Avoid (cover f γ) (fun z ↦ z.1.1 ∈ A) (x,t) (y,t+g) := by
  induction h with
  | here h => rw [add_zero]; exact ⟨h,.refl⟩
  | @move y z u i _ _ n z' ih =>
    exact ⟨ih.1,ih.2.tail ⟨⟨i,n,add_assoc t u _⟩,z'⟩⟩

theorem projectAbove {a b : Above V G}
    (h : Avoid (cover f γ) (fun z ↦ z.1.1 ∈ A) a b) :
    Journey f γ Set.univ A a.1 b.1 (b.2-a.2) := by
  obtain ⟨s,h⟩ := h
  induction h with
  | refl => rw [sub_self]; exact .here _ s
  | @tail y z _ p ih =>
    obtain ⟨⟨i,g,m⟩,k⟩ := p
    rw [← m,add_sub_right_comm]
    exact .move ih (Set.mem_univ _) g k

theorem Avoid.walk {H : Type} {D : Digraph H} {P : H → Prop} {a b : H}
    (h : Avoid D P a b) {Z : Finset H} (le : ∀ v, P v → v ∉ Z) :
    WalkAvoiding D a b Z := by
  obtain ⟨s,h⟩ := h
  obtain ⟨p,rfl,rfl,e⟩ := subpath_exists D h (fun _ _ k ↦ k.1)
  refine ⟨p.toDirWalk,rfl,rfl,?_⟩
  intro v hv
  by_cases t : v = p.start
  · subst v; exact le _ s
  obtain ⟨_,m⟩ := local_arc hv t
  exact le _ (e _ _ m).2

end GroupOptimization.GeneralDeltaIP.AstraWalks.Returns
