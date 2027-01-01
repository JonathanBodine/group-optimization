import GeneralDeltaIP.Paper5.Paint

/-! # Moving deletions of artificial leaves to the underlying vertices -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Paper.S5

open Matrix Finset GainGraphs GroupOptimization.GeneralDeltaIP.Flow Flow.Equality Flow.Wick
open scoped Classical

variable {V I G : Type} [AddCommGroup G] {w : ℕ}
    {f : I → Dart V} {γ : I → G} {τ : Terminals V w}
variable {X Y : Finset V} {d a : Bool} {g : G}

theorem moveChoices (sep : Separated τ) (att : Attached f τ) :
    ∃ q : V → V, (∀ u, u ∉ Set.range (fun z ↦ (τ z).1) → q u = u) ∧
      ∀ z x, (directed f).Adj (τ z) x → q (τ z).1 = x.1 := by
  have aux (u : V) : ∃ v, (u ∉ Set.range (fun z ↦ (τ z).1) → v = u) ∧
      ∀ z x, u = (τ z).1 → (directed f).Adj (τ z) x → v = x.1 := by
    by_cases h : ∃ z x, u = (τ z).1 ∧ (directed f).Adj (τ z) x
    · obtain ⟨z,x,rfl,edge⟩ := h
      refine ⟨x.1,fun n ↦ (n ⟨z,rfl⟩).elim,?_⟩
      intro j y eq hy
      obtain rfl := sep (show (τ z).1 = (τ j).1 from eq)
      exact (att _ _ _ edge hy).1
    exact ⟨u,fun _ ↦ rfl,fun z x e a ↦ (h ⟨z,x,e,a⟩).elim⟩
  choose q h using aux
  exact ⟨q,fun u ↦ (h u).1,fun z x ↦ (h _).2 z x rfl⟩

theorem moveCut (X : Finset V) (sep : Separated τ) (leaves : Leaves f τ) (att : Attached f τ) :
    ∃ Y : Finset V, Y.card ≤ X.card ∧ (∀ z, (τ z).1 ∉ Y) ∧
      ∀ a d g, Passage f γ τ Y a d g → Passage f γ τ X a d g := by
  let T := Set.range (fun z ↦ (τ z).1)
  obtain ⟨q,id,along⟩ := moveChoices sep att
  let Y := (X.image q).filter (· ∉ T)
  refine ⟨Y,(card_filter_le _ _).trans card_image_le,fun z h ↦
    (mem_filter.mp h).2 ⟨z,rfl⟩,?_⟩
  rintro a d g ⟨i,j,W,st,en,safe,rfl⟩
  refine ⟨i,j,W,st,en,?_,rfl⟩
  have step (x y : State V) (edge : (directed f).Adj x y) (hx : x.1 ∈ X)
      (ny : y.1 ∉ Y) (nx : x.1 ∉ Y) : False := by
    by_cases t : x.1 ∈ T
    · obtain ⟨z,hz⟩ := t
      obtain rfl := leaves z x y edge hz.symm
      exact ny (mem_filter.mpr ⟨(along z y edge) ▸ mem_image_of_mem q hx,(att z _ _ edge edge).2⟩)
    exact nx (mem_filter.mpr ⟨(id _ t) ▸ mem_image_of_mem q hx,t⟩)
  intro x hx bad
  have free (y : State V) (hy : y ∈ W.verts) : y.1 ∉ Y := fun h ↦ safe y hy (in_both.mpr h)
  have nx := free x hx
  have mem := in_both.mp bad
  by_cases last : x = W.finish
  · rcases List.mem_cons.mp hx with first | ary
    · exact portApart sep (d,j) (a,i) (en.symm.trans (last.symm.trans (first.trans st)))
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp ary
    exact step _ _ (turn (f := f) (x := (gainLift f γ).tail e)
      (y := (gainLift f γ).head e) ⟨e.1,reading f γ e⟩) mem (free ((gainLift f γ).tail e) (tail_mem_verts W he)) nx
  rw [walk_verts_eq] at hx
  rcases List.mem_append.mp hx with ary | h
  · obtain ⟨e,he,rfl⟩ := List.mem_map.mp ary
    exact step ((gainLift f γ).tail e) ((gainLift f γ).head e) ⟨e.1,reading f γ e⟩ mem
      (free _ (head_mem_verts W he)) nx
  exact last (List.mem_singleton.mp h)

end GroupOptimization.GeneralDeltaIP.Paper.S5
