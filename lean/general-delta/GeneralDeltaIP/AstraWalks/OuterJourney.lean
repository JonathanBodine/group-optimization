import GeneralDeltaIP.AstraWalks.PortColumn
import GeneralDeltaIP.AstraWalks.Journey

/-! # Embedding walks into the exterior with the same gain -/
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

namespace Cuts
open Trails
variable {P : Type} {o : P} {t : Bool}

variable {O : Box r w} {N : Named f D} {τ υ : ℕ}

variable {K : Cut F O} {J : Split f (Port O)} {p q : Port O}

variable {X : Finset (Site V O)} {j k : Fin w} {i t : Fin r}

variable [AddCommGroup G] {χ : AddChar G ℂ} {g g' : G}


abbrev Walk (N : Named f D) (K : Cut F O) (J : Split f (Port O)) (γ : I → G)
    (X : Finset (Site V O)) :=
  Journey J.dart (gain γ) (exterior N K J) (X : Set (Site V O))ᶜ

def grounds (F : Mosaic D r w) (O : Box r w) (X : Finset V) :=
  ((X : Set V) ∪ O.forbidden F)ᶜ

theorem unhit (e : x.1 ∉ X.toLeft) : (old (P := Port O) x).1 ∉ X :=
  fun h ↦ e (by simpa [old] using h)

theorem left (h : x.1 ∈ grounds F O X.toLeft) : (old (P := Port O) x).1 ∉ X :=
  unhit fun e ↦ h (Or.inl e)

theorem old_goes (J : Split f P) {i : I} (m : (f i).Goes x y) :
    (J.dart (.inl i)).Goes (old x) (old y) := by
  rcases m with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact .inl ⟨rfl,rfl⟩
  exact .inr ⟨rfl,rfl⟩

theorem embed (m : Matches N K J) (h : O.first ≤ O.last)
    (p : Journey f γ Set.univ (grounds F O X.toLeft) x y g) :
    Walk N K J γ X (old x) (old y) g := by
  induction p with
  | here k => exact .here _ (left k)
  | @move y z g i p _ t e ih =>
    have u : y.1 ∉ O.forbidden F := fun a ↦ p.finish (Or.inr a)
    have v : z.1 ∉ O.forbidden F := fun a ↦ e (Or.inr a)
    have w : retained O F (f i) := by
      rcases t with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · exact ⟨u,v⟩
      exact ⟨v,u⟩
    exact .move ih (m.retains h w) (old_goes _ t) (left e)

theorem blank_route (b : F.Blank (N.cost γ)) (p : Crawl F.graph A x y) :
    Journey f γ Set.univ A x y 0 := by
  obtain ⟨s,k⟩ := p
  induction k with
  | refl => exact .here _ s
  | @tail a d _ e ih =>
    have t : F.Arc a d := e.1
    have g := b _ _ t
    rw [Named.cost,dite_eq_left t.adj] at g
    have u := Journey.move ih (Set.mem_univ _) (N.valid t.adj) e.2
    rwa [g,zero_add] at u

theorem viaFence (m : Matches N K J) (h : O.first ≤ O.last) (b : F.Blank (N.cost γ))
    (p : Crawl F.graph (grounds F O X.toLeft) x y) :
    Walk N K J γ X (old x) (old y) 0 := embed m h (blank_route b p)

theorem stubTravel (m : Matches N K J) (h : O.first ≤ O.last) (b : F.Blank (N.cost γ))
    (u : intact F X p.1.val) :
    Walk N K J γ X (old (stub K p).start) (old (stub K p).finish) 0 := by
  have free (x) (e : x ∈ (stub K p).verts) : (old (P := Port O) x).1 ∉ X := by
    apply u.1
    apply (K p).path_col
    unfold stub at e
    split at e
    · exact (K p).rearSub.subset e
    exact (K p).frontSub.subset e
  let W (x : State V) := Walk N K J γ X (old (stub K p).start) (old x) 0
  have c := chain_of_arcs (P := stub K p) (R := (stub K p).toDirWalk.HasArc) (fun _ _ e ↦ e)
  have step (x y) (e : (stub K p).toDirWalk.HasArc x y) (z : W x) : W y := by
    have a := m.stub_edge h e
    have g := b _ _ ((K p).model (stubArc K p e))
    rw [Named.cost,dite_eq_left (is_arc e).1] at g
    have v := Journey.move z a (old_goes J (N.valid (is_arc e).1)) (free y (is_arc e).2.2)
    change Walk N K J γ X _ _ (0 + γ _) at v
    rwa [g,zero_add] at v
  exact c.induction W _ step (fun _ ↦ .here _ (free _ (List.head_mem _))) _ (List.getLast_mem _)

end Cuts
end GroupOptimization.GeneralDeltaIP.AstraWalks.Returns
