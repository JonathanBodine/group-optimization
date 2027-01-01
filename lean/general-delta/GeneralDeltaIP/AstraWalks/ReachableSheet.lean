import GeneralDeltaIP.AstraWalks.AnchorTerm
import GeneralDeltaIP.AstraWalks.Tape

/-! # The reachable sheet of an obstructed orientation -/
noncomputable section
namespace GroupOptimization.GeneralDeltaIP.AstraWalks.Returns
open GeneralDeltaIP.Flow GainGraphs Finset Marks DirectedPaths FenceClosure Orbits
open scoped Classical

variable {V I G : Type} {f : I → Dart V} {γ δ : I → G} {X R : Finset V} {S : Finset I}
  {x y z : State V} {T : Finset (State V)} {i : I} {φ : State V → G}
  {Ω : Finset V → Finset (State V)} {D : Digraph (State V)} {r w n m b p : ℕ}


open Atoms
variable {a d e j : Cell r w} {F : Mosaic D r w}
  {s l q : ℕ} {A B : Set V} {C : Set (Cell r w)}

namespace Anchor
open AstraWalks.Returns.Mosaic Cuts
variable {O : Box r w} {i t u : Fin r} {j k : Fin w} {τ L N : ℕ} {pos : 0 < r}
  {T B : Finset (State V)} {side : Bool}


variable {A : Set V} {Y : Set (State V)}

def reach (f : I → Dart V) (A : Set V) (F : Mosaic D r w) (pos : 0 < r) (side : Bool) :=
  {x | ∃ j, Crawl (directed f) A (term F pos side j) x}

def blocked (f : I → Dart V) (A : Set V) (F : Mosaic D r w) (pos : 0 < r) (side : Bool) :=
  ∀ i j, ¬Crawl (directed f) A (term F pos side i) (mate (term F pos side j))

theorem obstruction (h : ¬ Usable F pos f O m) :
    ∃ X : Finset V, X.card ≤ m ∧ ∃ side, blocked f (grounds F O X) F pos side := by
  unfold Usable Switches at h
  push Not at h
  obtain ⟨X,e,k⟩ := h
  refine ⟨X,e,?_⟩
  by_cases z : blocked f (grounds F O X) F pos true
  · exact ⟨true,z⟩
  unfold blocked at z
  push Not at z
  obtain ⟨i,j,u⟩ := z
  refine ⟨false,?_⟩
  intro a b m
  have p : Crawl (directed f) (grounds F O X) (mate (F.top pos a)) (mate (mate (F.top pos b))) := m
  rw [mate_twice] at p
  exact k ⟨i,j,u⟩ a b p

theorem sheet (h : blocked f A F pos side) (x) (p : x ∈ reach f A F pos side) :
    mate x ∉ reach f A F pos side := by
  obtain ⟨i,g⟩ := p
  rintro ⟨j,k⟩
  have v := k.rev
  rw [mate_twice] at v
  exact h i j (g.trans v)

def inside (f : I → Dart V) (Y : Set (State V)) : Digraph (State V) :=
  ⟨fun x y ↦ (directed f).Adj x y ∧ x ∈ Y ∧ y ∈ Y⟩

theorem named (f : I → Dart V) (Y : Set (State V)) : Nonempty (Named f (inside f Y)) :=
  ⟨⟨fun h ↦ h.1.choose,fun h ↦ h.1.choose_spec⟩⟩

theorem stay {B' : Set V} (a : x ∈ reach f A F pos side)
    (v : Crawl (directed f) B' x y) (le : B' ⊆ A) :
    y ∈ reach f A F pos side ∧ Crawl (inside f (reach f A F pos side)) B' x y := by
  obtain ⟨j,p⟩ := a
  obtain ⟨u,t⟩ := v
  induction t with
  | refl => exact ⟨⟨j,p⟩,.refl u⟩
  | @tail z y t e ih =>
    have k : y ∈ reach f A F pos side := by
      obtain ⟨j,g⟩ := ih.1
      exact ⟨j,g.1,g.2.tail ⟨e.1,le e.2⟩⟩
    exact ⟨k,ih.2.1,ih.2.2.tail ⟨⟨e.1,ih.1,k⟩,e.2⟩⟩

end Anchor
end GroupOptimization.GeneralDeltaIP.AstraWalks.Returns
