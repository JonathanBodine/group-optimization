import GroupOptimization.DeltaModularIP.Shared.Mosaic.Independent
import GroupOptimization.DeltaModularIP.Shared.Prune.Correct

/-! # Lifting the graph projection through the regular restriction -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Mosaic

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Block Grid Prune

variable {E M I J C V : Type} {U W : Space E} {Z : Space M} {X : Space I}
    {S T P D : Set E} {p : E → C} {f : I → E} {x : Bits E} {n k m d b : ℕ}

open Replication

theorem transfer [Fintype E] [Fintype M] (S : Set E) (e : M ≃ S)
    (eq : copies (project U S) e = Z)
    (minor : HasMinor Z X) (graph : Clique.Graphical Z ∨ Clique.Graphical (dual Z)) :
    GraphicProjection U X := by
  subst Z
  have h := (Minor.refl (U := project U S)).has.relabel e
  have back : HasMinor (copies (project U S) e) (project U S) := by
    have m := (Minor.refl (U := copies (project U S) e)).has.relabel e.symm
    have inv : LeftInverse (e : M → S) (e.symm : S → M) := e.apply_symm_apply
    rwa [copies_leftInverse _ inv] at m
  exact ⟨S,h.trans minor,graph.imp (fun g ↦ graphicMinor _ _ g back)
    (fun g ↦ graphicMinor _ _ g back.dual)⟩

theorem inside :
    open Triangular in
    ∀ {E I : Type} [Fintype E] [Fintype I] (U : Space E) (X : Space I) (S : Set E),
      GraphicProjection (project U S) X → GraphicProjection U X := by
  rintro E I _ _ U X S ⟨T,minor,graph⟩
  let l : T → E := fun i ↦ i.val.val
  have inj : Injective l := fun _ _ h ↦ Subtype.ext (Subtype.ext h)
  let e := Equiv.ofInjective l inj
  have eq : copies (project U (Set.range l)) e = project (project U S) T := by
    rw [Replication.copies,project,project,project,← Submodule.map_comp,← Submodule.map_comp]
    rfl
  exact transfer (Set.range l) e eq minor graph

theorem plain :
    open Triangular in
    ∀ k m, ∃ n, ∀ {E : Type} [Fintype E] (U : Space E),
      tau U ≤ k → HasMinor U (gradient n) → GraphicProjection U (gradient m) := by
  intro k m
  obtain ⟨r,draw⟩ := regularGrids m
  obtain ⟨n,prune⟩ := regularGrid k r
  refine ⟨n,?_⟩
  intro E _ U length minor
  obtain ⟨S,reg,small⟩ := prune U length minor
  exact inside U _ S ((draw _ reg).1 small)

theorem apex :
    open Triangular in
    ∀ k m, ∃ n, ∀ {E : Type} [Fintype E] (U : Space E),
      tau U ≤ k → HasMinor U (cone n) →
      ∃ S : Set E, HasMinor (project U S) (cone m) ∧ Clique.Graphical (project U S) := by
  intro k m
  obtain ⟨r,draw⟩ := regularGrids (m+2)
  obtain ⟨n,prune⟩ := regularCone k r
  refine ⟨n,?_⟩
  intro E _ U length minor
  obtain ⟨S,reg,small⟩ := prune U length minor
  obtain ⟨T,deep,graph⟩ := inside U _ S ((draw _ reg).2 small)
  exact ⟨T,deep.trans (cone_minor (by omega)),graph.resolve_right (forceCone _ _ (by omega) deep)⟩

end GroupOptimization.DeltaModularIP.Shared.Mosaic

end
