import GeneralDeltaChallenges.OddPathPacking
import Mathlib.Combinatorics.SimpleGraph.Tutte

/-! # Adding universal vertices for a prescribed matching deficiency -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Flow.Augment

open Finset Function SimpleGraph
open scoped Classical

variable {U : Type} {A : Finset U} {d : ℕ}

def real (F : Finset (A ⊕ Fin d)) : Finset U := F.toLeft.image Subtype.val

theorem subset (F : Finset (A ⊕ Fin d)) : real F ⊆ A := by
  intro x hx
  obtain ⟨y,_,rfl⟩ := mem_image.mp hx
  exact y.property

theorem mem_real (F : Finset (A ⊕ Fin d)) (x : A) :
    x.val ∈ real F ↔ Sum.inl x ∈ F := by
  constructor
  · intro hx
    obtain ⟨y,hy,e⟩ := mem_image.mp hx
    obtain rfl : y = x := Subtype.ext e
    exact mem_toLeft.mp hy
  · exact fun h ↦ mem_image.mpr ⟨x,mem_toLeft.mpr h,rfl⟩

def allowed (R : U → U → Prop) : A ⊕ Fin d → A ⊕ Fin d → Prop
  | .inl x, .inl y => R x y
  | _, _ => True

def graph (R : U → U → Prop) (sym : ∀ ⦃x y⦄, R x y → R y x)
    (A : Finset U) (d : ℕ) : SimpleGraph (A ⊕ Fin d) where
  Adj x y := x ≠ y ∧ allowed R x y
  symm := ⟨by
    rintro x y ⟨ne,h⟩
    refine ⟨ne.symm,?_⟩
    cases x <;> cases y
    · exact sym h
    all_goals trivial⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

theorem matched {R : U → U → Prop} {sym : ∀ ⦃x y⦄, R x y → R y x}
    {M : (graph R sym A d).Subgraph} (perfect : M.IsPerfectMatching) :
    ∃ X ⊆ A, X.card ≤ d ∧ Pairs R (A \ X) := by
  have pair (v) : ∃ w, M.Adj v w ∧ ∀ y, M.Adj v y → y = w :=
    Subgraph.isPerfectMatching_iff.mp perfect v
  choose f edge unique using pair
  have inv (x) : f (f x) = x := (unique _ _ (edge x).symm).symm
  let F := univ.image (fun i ↦ f (.inr i))
  refine ⟨real F,subset _,?_,?_⟩
  · exact card_image_le.trans (card_toLeft_le.trans
      (card_image_le.trans (by simp)))
  let g (u : U) := if h : u ∈ A then
    Sum.elim (fun x : A ↦ x.val) (fun _ ↦ u) (f (.inl ⟨u,h⟩)) else u
  have read (x y : A) (h : f (.inl x) = .inl y) : g x = y := by
    simp [g,x.property,h]
  have keep (x y : A) (h : f (.inl x) = .inl y) : x.val ∈ A \ real F := by
    refine mem_sdiff.mpr ⟨x.property,fun hx ↦ ?_⟩
    obtain ⟨i,_,hi⟩ := mem_image.mp ((mem_real F x).mp hx)
    have he := inv (.inr i)
    change f (Sum.inr i) = _ at hi
    rw [hi,h] at he
    contradiction
  refine ⟨g,?_⟩
  intro u hu
  let x : A := ⟨u,(mem_sdiff.mp hu).1⟩
  change g x ∈ _ ∧ R x (g x) ∧ g (g x) = x
  cases hx : f (Sum.inl x) with
  | inl y =>
    have hy := inv (.inl x)
    rw [hx] at hy
    have rel := M.adj_sub (edge (.inl x))
    rw [hx] at rel
    rw [read _ _ hx,read _ _ hy]
    exact ⟨keep _ _ hy,rel.2,rfl⟩
  | inr i =>
    have hi := inv (.inl x)
    rw [hx] at hi
    exact ((mem_sdiff.mp hu).2 ((mem_real F x).mpr
      (mem_image.mpr ⟨i,mem_univ _,hi⟩))).elim

end GroupOptimization.GeneralDeltaIP.Flow.Augment
