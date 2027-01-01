import GeneralDeltaIP.Paper6.ArityDouble
import GeneralDeltaIP.TerminalResult.Core

/-! # Rigidity of the computed partition and its graphic core -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Paper.S6.Arity

open Finset Matrix Module Binary Function Block
open Clique Relations Terminal
open scoped Classical

variable {E J R M : Type} [Fintype E] [Fintype J] {A X Y : Space E}
  {g : Bits E →ₗ[F] Bits R} {q p : E → J} {f : Bits E →ₗ[F] Bits M}

theorem supported_join (split : Clique.Independent X p)
    {x : Bits E} (hx : x ∈ X)
    (inside : ∀ i ∈ support x, piece X p (p i) ≤ Y) : x ∈ Y := by
  rw [← sum_pieces p x]
  refine Y.sum_mem fun j _ ↦ ?_
  by_cases hit : ∃ i ∈ support x, p i = j
  · obtain ⟨i,hi,rfl⟩ := hit
    exact inside i hi (mem_piece.mpr ⟨split _ _ hx, Set.support_indicator_subset ..⟩)
  have empty : (p ⁻¹' {j}).indicator x = 0 := by
    funext i
    by_cases hi : i ∈ p ⁻¹' {j}
    · rw [Set.indicator_of_mem hi]
      exact by_contra fun ne ↦ hit ⟨i,ne,hi⟩
    exact Set.indicator_of_notMem hi _
  rw [empty]
  exact Y.zero_mem

variable [Fintype R]

theorem Levels.rigid (h : Levels A g q p) :
    Rigid (A.comap (load (splitSpace A p) p)) (g.comp (load (splitSpace A p) p)) := by
  intro S proper
  by_contra! low
  rw [← marker_image] at low
  let X := splitSpace A p
  let Y := A ⊔ (only S).map (load X p)
  let D := {i | ¬piece X p (p i) ≤ Y}
  have incl : A ≤ Y := le_sup_left
  have below : Y ≤ X := marker_below h.stage
  have w : Whole p D := by
    intro i j eq mem
    change ¬piece X p (p j) ≤ Y
    rw [← eq]
    exact mem
  have inside : keep A D ≤ Y := by
    intro x hx
    obtain ⟨y,hy,rfl⟩ := Wing.mem_keep_iff.mp hx
    have other : Dᶜ.indicator y ∈ Y := by
      have mem : Dᶜ.indicator y ∈ X := by
        intro j
        by_cases hit : Disjoint (fiber p j) Dᶜ
        · rw [Set.indicator_indicator,Set.disjoint_iff_inter_eq_empty.mp hit,Set.indicator_empty]
          exact Submodule.zero_mem _
        obtain ⟨i,hi,hd⟩ := Set.not_disjoint_iff.mp hit
        have sub : fiber p j ⊆ Dᶜ := fun _ hj ↦ w.compl (Eq.trans hi (Eq.symm hj)) hd
        rw [masked sub]
        exact mask_mem _ hy
      apply supported_join h.stage.split mem
      exact fun i hi ↦ not_not.mp (Set.support_indicator_subset hi)
    exact (Y.add_mem_iff_left other).mp ((split_compl D y).symm ▸ incl hy)
  have small : width A g D ≤ 2 := by
    have subset : keep A D ≤ Y ⊓ (only Sᶜ).map (load X p) :=
      fun _ hx ↦ ⟨inside hx,marker_small h.stage.split (below (inside hx)) (fun _ hi ↦
        supported_keep hx hi)⟩
    exact (Submodule.finrank_mono (Submodule.map_mono subset)).trans (Nat.le_of_lt_succ low)
  have miss (i) (hi : i ∈ D) : ¬keep A (fiber p (p i)) ≤ Y := by
    rw [← split_piece]
    exact hi
  have none (i : E) : i ∉ D := by
    intro hi
    rcases h.high _ w small (fun j hj k ↦ miss j hj (k.trans incl)) with single | ⟨few,big⟩
    · exact miss i hi ((single.whole w hi) ▸ inside)
    by_cases unique : ∀ j ∈ D, p i = p j
    · have all : Single p D := fun _ hx _ hy ↦ (unique _ hx).symm.trans (unique _ hy)
      exact miss i hi ((all.whole w hi) ▸ inside)
    push Not at unique
    obtain ⟨j,hj,ne⟩ := unique
    exact miss i hi (h.single_of_two w few big inside incl hi hj ne)
  apply proper
  apply eq_top_iff.mpr
  intro x _
  exact in_markers.mpr (supported_join h.stage.split
    ((load_range h.stage.split).le ⟨x,rfl⟩) (fun i _ ↦ not_not.mp (none i)))

theorem Levels.graphic [Fintype M] (h : Levels A g q p)
    (ker : LinearMap.ker g = A ⊓ LinearMap.ker f) (mapping : Pair.Mapping A f)
    (four : 4 ≤ Fintype.card M) :
    ∃ (V : Type) (_ : Fintype V) (u : Bits E →ₗ[F] Bits (M ⊕ V)),
      (∀ x z, x ∈ splitSpace A p ∧ u x = terminal M V z ↔ x ∈ A ∧ f x = z) ∧
      Pair.Cells (splitSpace A p) p u := by
  let X := splitSpace A p
  have eq : LinearMap.ker (g.comp (load X p)) =
      A.comap (load X p) ⊓ LinearMap.ker (f.comp (load X p)) := by
    rw [LinearMap.ker_comp,ker,Submodule.comap_inf,LinearMap.ker_comp]
  obtain ⟨V,iv,t,ren,simple⟩ := graphicCore _ _ _ four (h.mapping ker mapping) eq h.rigid
  obtain ⟨u,same,cells⟩ := markerCells _ _ _ _ _ _ h.stage t ren
    (fun e ↦ by convert simple e using 3)
  exact ⟨V,iv,u,same,cells⟩

end GroupOptimization.GeneralDeltaIP.Paper.S6.Arity
