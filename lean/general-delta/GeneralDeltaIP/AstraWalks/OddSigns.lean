import GeneralDeltaIP.AstraWalks.Objects
import GeneralDeltaIP.PortRounding.Results

/-! # A flexible odd set in the link graph needs both signs at every site -/

noncomputable section
namespace GroupOptimization.GeneralDeltaIP.AstraWalks.Ports
open GeneralDeltaIP.Flow Signs DirectedPaths Finset Relation
open scoped Classical

variable {V I P : Type} {f : I → Dart V} {p : P → State V}
  {x y z : Node I P} {s : State V} {a b : Place V I P}
  {L : List (Node I P)} {W : List (Place V I P)} {i j : P}

open Equality Wick Pairings Matrix
variable {G : Type} [AddCommGroup G] {γ : Node I P → G} {χ : AddChar G ℂ}
open Trails
variable {S T₀ : Finset (Node I P)}

theorem opposite (a : spot f p x = some (mate s)) (b : spot f p y = some s) :
    (directed (dirs f p)).Adj x (mate y) := by
  rcases s with ⟨v,_|_⟩
  · exact ⟨⟨(x,y),spot_unique a b rfl (by simp [mate]),v,a,b⟩,.inl ⟨rfl,rfl⟩⟩
  exact ⟨⟨(y,x),spot_unique b a rfl (by simp [mate]),v,b,a⟩,
    .inr ⟨(mate_twice _).symm,rfl⟩⟩

theorem spots (h : (directed (dirs f p)).Adj x (mate y)) :
    ∃ s, spot f p x = some (mate s) ∧ spot f p y = some s := by
  obtain ⟨e,a⟩ := h
  obtain ⟨v,m,n⟩ := e.property.2
  have t : mate (mate y) = y := mate_twice _
  rcases a with ⟨rfl,u⟩|⟨rfl,u⟩
  · rw [u] at t
    refine ⟨(v,false),m,?_⟩
    simpa only [← t,dirs,mate_twice] using n
  rw [u] at t
  refine ⟨(v,true),?_,?_⟩
  · simp only [dirs,mate_twice]; exact n
  simpa only [← t,dirs,mate_twice] using m

theorem step_directions (f : I → Dart V) (p : P → State V) :
    steps f p = directed (dirs f p) := by
  ext x y
  constructor
  · rintro ⟨s,a,b⟩
    simpa only [mate_twice] using opposite a b
  intro h
  exact spots (y := mate y) (by simpa only [mate_twice] using h)

theorem otherSign (h : Flexible (Edge (directed (dirs f p))) S) (a : x ∈ S) :
    ∃ y ∈ S, ∃ s, spot f p x = some (mate s) ∧ spot f p y = some s := by
  by_cases b : mate x ∈ S
  · obtain ⟨σ,t⟩ := h.2.2.2 _ b
    have dec : (fun a b : Node I P ↦ Classical.propDecidable (a = b)) =
        (inferInstance : DecidableEq (Node I P)) := Subsingleton.elim _ _
    rw [dec] at t
    obtain ⟨m,e,_⟩ := t x (mem_erase.mpr ⟨Ne.symm (mate_distinct _),a⟩)
    exact ⟨_,(mem_erase.mp m).2,spots (e.resolve_left (mem_erase.mp m).1)⟩
  obtain ⟨σ,w,t⟩ := h.2.2.1
  exact ⟨_,w.mapsTo a,spots ((t _ a).resolve_left (fun e ↦ b (e ▸ w.mapsTo a)))⟩

end GroupOptimization.GeneralDeltaIP.AstraWalks.Ports