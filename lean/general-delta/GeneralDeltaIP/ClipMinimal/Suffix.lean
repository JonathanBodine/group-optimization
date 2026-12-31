import GeneralDeltaIP.ClipMinimal.Splice

/-! # Relative minimality on terminal segments

Any competing linkage in the restricted graph stays in the clipped
region. Restoring the original prefixes would contradict minimality.
-/

namespace GroupOptimization.GeneralDeltaIP.Flow

open DirectedPaths Finset
open scoped Classical

variable {U : Type} [DecidableEq U] {D H : Digraph U} {n : ℕ}

theorem suffixMinimal (P : Linkage D n) (A : Set U) (minimal : RelMinimal P H)
    (closed : ∀ ⦃x y⦄, P.arcGraph.Adj x y → x ∈ A → y ∈ A) :
    ∃ (k : ℕ) (C : Linkage D k), k ≤ n ∧
      (∃ e : Fin k ↪ Fin n, (∀ i x, x ∈ (C.paths i).verts ↔ x ∈ (P.paths (e i)).verts ∧ x ∈ A) ∧
        ∀ i, (∃ x ∈ (P.paths i).verts, x ∈ A) → ∃ j, e j = i) ∧
      RelMinimal C (⟨fun x y ↦ H.Adj x y ∧ x ∈ A ∧ y ∈ A⟩ : Digraph U) := by
  obtain ⟨k, C, e, cut, cover⟩ := Clip.extract P A closed
  refine ⟨k, C, by simpa using Fintype.card_le_of_embedding e,
    ⟨e, fun i ↦ (cut i).mem, cover⟩, ?_⟩
  have old {x y} (arc : C.arcGraph.Adj x y) : P.arcGraph.Adj x y := by
    obtain ⟨i, mem⟩ := arc
    exact Clip.chain_iff.mp ((Clip.self_chain P _).suffix (cut i).sub) _ _ mem
  have region {x y} (arc : C.arcGraph.Adj x y) : x ∈ A ∧ y ∈ A := by
    obtain ⟨i, mem⟩ := arc
    obtain ⟨hx, hy⟩ := List.of_mem_zip mem
    exact ⟨(cut i).inside _ hx, (cut i).inside _ (List.mem_of_mem_tail hy)⟩
  rintro u v arc outside ⟨L, starts, ends⟩
  apply minimal u v (old arc) (fun h ↦ outside ⟨h, region arc⟩)
  let H' : Digraph U := ⟨fun x y ↦ H.Adj x y ∧ x ∈ A ∧ y ∈ A⟩
  let G := deleteArc (H' ⊔ C.arcGraph) u v
  let F := deleteArc (H ⊔ P.arcGraph) u v
  have le : G ≤ F := by
    intro x y h
    exact ⟨h.1.imp (fun a ↦ a.1) old, h.2⟩
  let Q : Linkage F k :=
    ⟨fun i ↦ ⟨⟨_, (L.paths i).nonempty, (L.paths i).chain.imp (fun _ _ h ↦ le h)⟩,
      (L.paths i).nodup⟩, L.disjoint⟩
  refine Clip.restore cut cover Q starts ends ?_ ?_
  · intro i
    have mem : (L.paths i).start ∈ C.starts := by
      rw [← starts]
      exact mem_image_of_mem _ (mem_univ i)
    obtain ⟨j, _, eq⟩ := mem_image.mp mem
    have hs : (L.paths i).start ∈ A := by rw [← eq]; exact (cut j).inside _ (List.head_mem _)
    have step : ∀ ⦃x y⦄, G.Adj x y → x ∈ A → y ∈ A :=
      fun _ _ h _ ↦ h.1.elim (fun a ↦ a.2.2) (fun a ↦ (region a).2)
    exact Clip.propagate (L.paths i).chain step _ hs
  intro x y h out
  exact ⟨Or.inr h, fun eq ↦ out ((Prod.mk.inj eq).1.symm ▸ (region arc).1)⟩

end GroupOptimization.GeneralDeltaIP.Flow
