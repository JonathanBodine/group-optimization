import GeneralDeltaChallenges.MarkInside
import GeneralDeltaIP.MarkPool.Basic

/-! # Corners and paths inside a piece -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Mark

open Finset Matrix Module Binary Function Block Wing
open scoped Classical

variable {ι C V : Type} {G : Ends ι V} {r : Fin 3 → ι} {a : Fin 3 → V}
    {cog : Bool} {Y L E : Set ι} {x y : V} {A : Set V}

theorem Form.inj (form : Form G cog r a) : Injective a := by
  unfold Form at form
  split at form
  · obtain ⟨u,h⟩ := form
    exact h.1
  exact form.1

theorem Meets.incident {i : ι} (h : Meets G i x y) :
    Incident G i x ∧ Incident G i y := by
  rcases h with h | h
  · exact ⟨.inl h.1,.inr h.2⟩
  exact ⟨.inr h.2,.inl h.1⟩

theorem Near.touches (h : Near G E x y) : x ∈ touches G E ∧ y ∈ touches G E := by
  obtain ⟨i,hi,m⟩ := h
  exact ⟨⟨i,hi,m.incident.1⟩,⟨i,hi,m.incident.2⟩⟩

theorem Form.corner (form : Form G cog r a) (h : Set.range r ⊆ L) (i : Fin 3) :
    a i ∈ touches G L := by
  unfold Form at form
  split at form
  · obtain ⟨u,_,_,m,_⟩ := form
    exact ⟨_,h (Set.mem_range_self i),(m i).incident.2⟩
  obtain ⟨_,p,q,_⟩ := form
  fin_cases i
  · exact ⟨_,h (Set.mem_range_self 0),p.incident.1⟩
  · exact ⟨_,h (Set.mem_range_self 0),p.incident.2⟩
  exact ⟨_,h (Set.mem_range_self 1),q.incident.2⟩

theorem Arm.inside (h : Arm G E x y A) (sub : E ⊆ L) (atX : x ∈ touches G L) :
    A ⊆ touches G L := by
  refine h.full (fun v ↦ v ∈ touches G L) ?_ _ h.start atX
  intro u _ v _ edge _
  obtain ⟨i,hi,m⟩ := edge.touches.2
  exact ⟨i,sub hi,m⟩

theorem Joined.single (G : Ends ι V) (E : Set ι) (x : V) : Joined G E {x} := by
  rintro _ _ _ rfl h _ rfl
  exact h

theorem Arm.trivial (G : Ends ι V) (E : Set ι) (x : V) : Arm G E x x {x} := by
  refine ⟨rfl,rfl,Joined.single _ _ _,?_,fun h ↦ (h rfl).elim⟩
  exact fun _ _ _ h ↦ (h.2 h.1).elim

end GroupOptimization.GeneralDeltaIP.Mark
