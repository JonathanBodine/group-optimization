import GeneralDeltaIP.MatchBarrier.Components

/-! # Matching or an odd-component barrier -/

namespace GroupOptimization.GeneralDeltaIP.Flow

open Finset Function SimpleGraph
open scoped Classical

namespace Augment

variable {U : Type} {A : Finset U} {d : ℕ} {R : U → U → Prop}
    {sym : ∀ ⦃x y⦄, R x y → R y x}

theorem violation (even : Even (Nat.card (A ⊕ Fin d))) {s : Set (A ⊕ Fin d)}
    (bad : (graph R sym A d).IsTutteViolator s) :
    ∃ X B, Barrier R A X B ∧ X.card + d < B.card := by
  have deleted (i : Fin d) : Sum.inr i ∈ s := by
    apply removes even bad
    intro x ne
    refine ⟨ne,?_⟩
    cases x <;> trivial
  let X := real s.toFinset
  have size : X.card + d = s.ncard := by
    have full : s.toFinset.toRight = univ := by
      ext i
      simp only [mem_toRight, Set.mem_toFinset, deleted, mem_univ]
    rw [Set.ncard_eq_toFinset_card',← card_toLeft_add_card_toRight (u := s.toFinset),
      full,card_univ,Fintype.card_fin]
    exact congrArg (· + d) (card_image_of_injective _ Subtype.val_injective)
  let H := (⊤ : (graph R sym A d).Subgraph).deleteVerts s
  have old (x : H.verts) : ∃ u : A, x.val = Sum.inl u := by
    cases h : x.val with
    | inl u => exact ⟨u,rfl⟩
    | inr i => exact (x.property.2 (h.symm ▸ deleted i)).elim
  choose f read using old
  have inj : Injective (fun x ↦ (f x).val) := by
    intro x y h
    exact Subtype.ext (by rw [read x,read y,show f x = f y from Subtype.ext h])
  have lands (x) : (f x).val ∈ A \ X := by
    refine mem_sdiff.mpr ⟨(f x).property,fun h ↦ x.property.2 ?_⟩
    rw [read x]
    exact Set.mem_toFinset.mp ((mem_real _ _).mp h)
  have covers (y) (hy : y ∈ A \ X) : ∃ x, (f x).val = y := by
    let u : A := ⟨y,(mem_sdiff.mp hy).1⟩
    have left : Sum.inl u ∉ s := fun h ↦
      (mem_sdiff.mp hy).2 ((mem_real _ u).mpr (Set.mem_toFinset.mpr h))
    let x : H.verts := ⟨Sum.inl u,trivial,left⟩
    exact ⟨x,congrArg Subtype.val (Sum.inl.inj (read x).symm : f x = u)⟩
  have edges (x y) (ne : x ≠ y) (rel : R (f x) (f y)) : H.coe.Adj x y := by
    refine ⟨x.property,y.property,fun h ↦ ne (Subtype.ext h),?_⟩
    rw [read x,read y]
    exact rel
  obtain ⟨B,bar,card⟩ := recover (subset _) H.coe _ inj lands covers edges
  refine ⟨X,B,bar,?_⟩
  rw [size,card]
  exact bad

end Augment

theorem matchBarrier : MatchBarrier := by
  intro U _ R sym A d parity
  have even : Even (Nat.card (A ⊕ Fin d)) := by
    simpa [Nat.card_eq_fintype_card] using parity
  by_cases h : ∃ M : (Augment.graph R sym A d).Subgraph, M.IsPerfectMatching
  · obtain ⟨_,perfect⟩ := h
    exact .inl (Augment.matched perfect)
  obtain ⟨s,bad⟩ := exists_isTutteViolator (not_exists.mp h) even
  exact .inr (Augment.violation even bad)

end GroupOptimization.GeneralDeltaIP.Flow
