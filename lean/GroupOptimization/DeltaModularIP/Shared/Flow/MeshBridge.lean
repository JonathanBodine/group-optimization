module

public import GroupOptimization.Digraph.FenceClosure
import all GroupOptimization.Digraph.FenceClosure

/-! # The rectangular mesh of a fence

Use the whole fence as the protected window. A cell consists of
the incoming row and column intervals ending at its contact. There
are no return edges, so every bag stays inside the fence.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Flow

open DirectedPaths FenceClosure

private theorem arc_adj {U : Type} {D : Digraph U} {P : DirWalk D} {x y : U}
    (h : P.HasArc x y) : D.Adj x y := by
  obtain ⟨i, hi, eq⟩ := List.mem_iff_getElem.mp h
  simp only [List.length_zip, List.length_tail, lt_min_iff] at hi
  simp only [List.getElem_zip, List.getElem_tail, Prod.mk.injEq] at eq
  obtain ⟨rfl, rfl⟩ := eq
  exact P.chain.getElem i (by omega)

public theorem meshModel {U : Type} [DecidableEq U] {D : Digraph U} {r c : ℕ}
    (F : AlternatingFence D r c) :
    ∃ M : InModel D (FenceClosure.Board r c (fun _ ↦ True) (fun _ _ ↦ False)),
      (∀ ij, M.root ij = (F.contact ij.1 ij.2).finish) ∧
      (∀ ij, ∀ x ∈ M.bag ij, F.UsesVertex x) := by
  let L : Window r c r c :=
    ⟨(OrderIso.refl _).toOrderEmbedding, (OrderIso.refl _).toOrderEmbedding, fun _ ↦ rfl⟩
  let M : InModel D (FenceClosure.Board r c (fun _ ↦ True) (fun _ _ ↦ False)) := {
    bag := L.cell F
    root := fun ij ↦ (F.contact ij.1 ij.2).finish
    mem := fun _ ↦ L.cell_contact F (finish_mem _)
    unique := fun ha hb ↦ L.cell_unique F ha hb
    route := by
      rintro ⟨i, j⟩ ⟨k, l⟩ (⟨rfl, step⟩ | ⟨rfl, _, dir⟩ | ⟨_, _, impossible⟩)
      · exact Route.mono ((L.vertical F (L.col j)).route (G := D) arc_adj step)
          fun _ h ↦ Or.inr h
      · have eq : (L.horizontal F i).rank j + 1 = (L.horizontal F i).rank l := by
          rcases dir with ⟨hp, step⟩ | ⟨hp, step⟩
          · simpa [Window.horizontal, hp] using step
          · change i.val % 2 = 1 at hp
            change l.val + 1 = j.val at step
            simp only [Window.horizontal, show ¬ i.val % 2 = 0 by omega, ite_false, Fin.val_rev]
            omega
        exact Route.mono ((L.horizontal F i).route (G := D) arc_adj eq) fun _ h ↦ Or.inl h
      · exact impossible.elim }
  refine ⟨M, fun _ ↦ rfl, ?_⟩
  rintro ⟨i, j⟩ x (row | col)
  · exact Or.inl ⟨i, row.1⟩
  exact Or.inr ⟨j, col.1⟩

end GroupOptimization.DeltaModularIP.Shared.Flow
