import GeneralDeltaIP.MatchBarrier.Basic

/-! # Odd components surviving a Tutte violation -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Flow.Augment

open Finset Function SimpleGraph
open scoped Classical

variable {V U : Type} [Fintype V]

/-- An undeleted universal vertex would put all remaining vertices together.
The only possible violation would be at the empty set, ruled out by parity. -/
theorem removes {G : SimpleGraph V} (even : Even (Nat.card V)) {s : Set V}
    (bad : G.IsTutteViolator s) (v : V) (all : ∀ x, v ≠ x → G.Adj v x) :
    v ∈ s := by
  by_contra hv
  let H := (⊤ : G.Subgraph).deleteVerts s
  let z : H.verts := ⟨v,trivial,hv⟩
  have mem (C : H.coe.ConnectedComponent) : z ∈ C.supp := by
    obtain ⟨x,hx⟩ := C.nonempty_supp
    by_cases h : z = x
    · exact h.symm ▸ hx
    exact C.mem_supp_of_adj_mem_supp hx
      ⟨x.property,z.property,(all x (fun e ↦ h (Subtype.ext e))).symm⟩
  have upper : H.coe.oddComponents.ncard ≤ 1 :=
    Set.ncard_le_one_iff_subsingleton.mpr fun C _ D _ ↦
      ConnectedComponent.eq_of_common_vertex (mem C) (mem D)
  change s.ncard < H.coe.oddComponents.ncard at bad
  have odd : Odd H.coe.oddComponents.ncard := by
    rw [show H.coe.oddComponents.ncard = 1 by omega]
    exact odd_one
  have wrong := (odd_ncard_oddComponents _).mp odd
  have empty : s = ∅ := (Set.ncard_eq_zero (Set.toFinite s)).mp (by omega)
  exact Nat.not_even_iff_odd.mpr wrong (by simpa [H,empty] using even)

/-- Read odd components on the original labels. -/
theorem recover {A X : Finset U} {R : U → U → Prop} (sub : X ⊆ A)
    (G : SimpleGraph V) (f : V → U) (inj : Injective f)
    (lands : ∀ x, f x ∈ A \ X)
    (covers : ∀ y ∈ A \ X, ∃ x, f x = y)
    (edges : ∀ x y, x ≠ y → R (f x) (f y) → G.Adj x y) :
    ∃ B, Barrier R A X B ∧ B.card = G.oddComponents.ncard := by
  let part (C : G.ConnectedComponent) := C.supp.toFinset.image f
  have mem (C : G.ConnectedComponent) (x : V) : f x ∈ part C ↔ x ∈ C.supp := by
    simp only [part,mem_image,Set.mem_toFinset,inj.eq_iff,exists_eq_right]
  have distinct : Injective part := by
    intro C D same
    obtain ⟨x,hx⟩ := C.nonempty_supp
    exact ConnectedComponent.eq_of_common_vertex hx ((mem D x).mp (same ▸ (mem C x).mpr hx))
  refine ⟨G.oddComponents.toFinset.image part,⟨sub,?_,?_⟩,?_⟩
  · intro S hS
    obtain ⟨C,hC,rfl⟩ := mem_image.mp hS
    refine ⟨?_,?_,?_⟩
    · intro x hx
      obtain ⟨v,_,rfl⟩ := mem_image.mp hx
      exact lands v
    · change Odd (C.supp.toFinset.image f).card
      rw [card_image_of_injective _ inj,← Set.ncard_eq_toFinset_card']
      exact Set.mem_toFinset.mp hC
    · intro x hx y hy rel
      obtain ⟨u,hu,rfl⟩ := mem_image.mp hx
      obtain ⟨v,rfl⟩ := covers y hy
      by_cases same : u = v
      · exact same ▸ hx
      exact (mem C v).mpr (C.mem_supp_of_adj_mem_supp (Set.mem_toFinset.mp hu)
        (edges u v same rel))
  · intro S hS T hT ne
    obtain ⟨C,_,rfl⟩ := mem_image.mp hS
    obtain ⟨D,_,rfl⟩ := mem_image.mp hT
    apply Finset.disjoint_left.mpr
    intro x hx hy
    obtain ⟨u,_,rfl⟩ := mem_image.mp hx
    exact ne (congrArg part (ConnectedComponent.eq_of_common_vertex
      ((mem C u).mp hx) ((mem D u).mp hy)))
  · rw [card_image_of_injective _ distinct,Set.ncard_eq_toFinset_card']

end GroupOptimization.GeneralDeltaIP.Flow.Augment
