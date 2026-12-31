import GeneralDeltaIP.WalkPattern.Touched

/-! # Recovering the independent set from its missed arcs and initial bit -/

namespace GroupOptimization.GeneralDeltaIP.Stable

open Finset
open scoped Classical

variable {V : Type} [Fintype V] {G : Graph V} {A S : Finset V} {z : V}
    {D H : Finset (Node V × Node V)} {u v : Node V}

theorem mem_transitions :
    (u,v) ∈ transitions D H ↔ ∃ a b, (a,b) ∈ D ∧ a.1 = u.1 ∧ b.1 = v.1 ∧
      v.2 = if (a,b) ∈ H then false else !u.2 := by
  simp only [transitions, mem_filter, mem_univ, true_and]

private theorem touched_reach (thin : Thin D (z,false) (z,true)) {x : V} (hx : x ∈ touched D) :
    ∃ v, CanReach D (z,false) v ∧ v.1 = x := by
  obtain ⟨u, v, e, h⟩ := mem_touched.mp hx
  have path := (thinEnds thin u v e).1
  rcases h with rfl | rfl
  · exact ⟨u, path, rfl⟩
  · exact ⟨v, .tail path e, rfl⟩

variable (ok : ∀ a b, (a,b) ∈ D → arc G A a b) (ind : Independent G S)

omit [Fintype V] in
include ok ind in
private theorem follow (e : (u,v) ∈ D) :
    decide (v.1 ∈ S) = if (u,v) ∈ dropSet D S then false else !decide (u.1 ∈ S) := by
  by_cases hu : u.1 ∈ S
  · have hv : v.1 ∉ S := fun h ↦ ind hu h (ok u v e).2.2.1
    simp [dropSet, hu, hv]
  by_cases hv : v.1 ∈ S <;> simp [dropSet, e, hu, hv]

include ok ind in
private theorem read_path (path : CanReach D (z,false) v) :
    CanReach (transitions D (dropSet D S)) (z,decide (z ∈ S)) (v.1,decide (v.1 ∈ S)) := by
  induction path with
  | refl => exact .refl
  | tail _ e ih =>
    exact .tail ih (mem_transitions.mpr ⟨_, _, e, rfl, rfl, follow ok ind e⟩)

include ok ind in
private theorem read_sound
    (path : CanReach (transitions D (dropSet D S)) (z,decide (z ∈ S)) v) :
    v.2 = decide (v.1 ∈ S) := by
  induction path with
  | refl => rfl
  | tail _ e ih =>
    obtain ⟨a,b,edge,x,y,step⟩ := mem_transitions.mp e
    rw [step, ih, ← x, ← y, follow ok ind edge]

theorem walkPattern : WalkPattern := by
  intro V _ G A z D thin ok S ind
  ext x
  rw [pattern, mem_filter, mem_inter]
  constructor
  · rintro ⟨hx, path⟩
    exact ⟨of_decide_eq_true (read_sound ok ind path).symm, hx⟩
  · rintro ⟨hs, hx⟩
    obtain ⟨v, path, rfl⟩ := touched_reach thin hx
    exact ⟨hx, by simpa [hs] using read_path ok ind path⟩

end GroupOptimization.GeneralDeltaIP.Stable
