import GeneralDeltaChallenges.PathHit
import GroupOptimization.TU.TreePathRecognition

namespace GroupOptimization.GeneralDeltaIP.PathHit

open Finset TreePaths Polyhedra
open scoped Classical

variable {r : ℕ} {T : TreeEdges r}

private theorem constant_on (tree : T.Tree) (F : Fin (r+1) → Prop)
    (agree : ∀ i, F (T.tail i) ↔ F (T.head i)) {x y : Fin (r+1)} :
    F x ↔ F y := by
  have h := tree.2 x y
  induction h with
  | rel a b edge =>
    obtain ⟨i,_,rfl,rfl⟩ := edge
    exact agree i
  | refl => exact Iff.rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

private theorem edge_same (T : TreeEdges r) {i k : Fin r} (ne : k ≠ i) :
    T.tail k ∈ cuts T i ↔ T.head k ∈ cuts T i := by
  have h : T.joined {l | l ≠ i} (T.tail k) (T.head k) := .rel _ _ ⟨k,ne,rfl,rfl⟩
  simp only [cuts,mem_filter,mem_univ,true_and]
  exact not_congr ⟨fun a ↦ .trans _ _ _ a h,fun a ↦ .trans _ _ _ a (.symm _ _ h)⟩

private theorem root_out (T : TreeEdges r) (i : Fin r) : 0 ∉ cuts T i :=
  fun hi ↦ (mem_filter.mp hi).2 (.refl _)

private theorem inside (tree : T.Tree) {i j : Fin r} (ne : i ≠ j)
    (h : T.tail i ∈ cuts T j) : cuts T i ⊆ cuts T j := by
  by_cases other : T.tail j ∈ cuts T i
  · have all := constant_on tree (fun v ↦ v ∈ cuts T i ∨ v ∈ cuts T j) (by
      intro k
      by_cases a : k = i
      · subst k
        exact iff_of_true (.inr h) (.inr ((edge_same T ne).mp h))
      by_cases b : k = j
      · subst k
        exact iff_of_true (.inl other) (.inl ((edge_same T ne.symm).mp other))
      exact or_congr (edge_same T a) (edge_same T b)) (x := T.tail i) (y := 0)
    exact False.elim ((all.mp (.inr h)).elim (root_out T i) (root_out T j))
  intro v
  have all := constant_on tree (fun v ↦ v ∈ cuts T i → v ∈ cuts T j) (by
    intro k
    by_cases a : k = i
    · subst k
      exact iff_of_true (fun _ ↦ h) (fun _ ↦ (edge_same T ne).mp h)
    by_cases b : k = j
    · subst k
      exact iff_of_true (fun x ↦ (other x).elim)
        (fun x ↦ (other ((edge_same T ne.symm).mpr x)).elim)
    exact imp_congr (edge_same T a) (edge_same T b)) (x := 0) (y := v)
  exact all.mp (fun h0 ↦ (root_out T i h0).elim)

private theorem nesting (tree : T.Tree) : nested (cuts T) := by
  intro i j
  by_cases e : i = j
  · subst j
    exact .inl (Subset.refl _)
  by_cases a : T.tail i ∈ cuts T j
  · exact .inl (inside tree e a)
  by_cases b : T.tail j ∈ cuts T i
  · exact .inr (.inl (inside tree (Ne.symm e) b))
  refine .inr (.inr (Finset.disjoint_left.mpr ?_))
  intro v vi vj
  apply root_out T i
  have all := constant_on tree (fun x ↦ x ∈ cuts T i ∧ x ∈ cuts T j) (by
    intro k
    by_cases u : k = i
    · subst k
      exact iff_of_false (fun h ↦ a h.2) (fun h ↦ a ((edge_same T e).mpr h.2))
    by_cases w : k = j
    · subst k
      exact iff_of_false (fun h ↦ b h.1) (fun h ↦ b ((edge_same T (Ne.symm e)).mpr h.1))
    exact and_congr (edge_same T u) (edge_same T w)) (x := v) (y := 0)
  exact (all.mp ⟨vi,vj⟩).1

private theorem away (tree : T.Tree) (i : Fin r) (v : Fin (r+1)) :
    v ∈ cuts T i ↔ ¬ (T.joined {k | k ≠ i} (T.head i) 0 ↔
      T.joined {k | k ≠ i} (T.head i) v) := by
  let P : ColumnPairs r 1 := ⟨fun _ ↦ 0,fun _ ↦ v⟩
  simp only [cuts,mem_filter,mem_univ,true_and]
  apply not_congr
  change T.joined {k | k ≠ i} (P.tail 0) (P.head 0) ↔ _
  rw [joined_iff_path_support T P tree]
  simp only [Set.mem_ofPred_eq,ne_eq,not_not,forall_eq]
  change ((if T.joined {k | k ≠ i} (T.head i) v then (1 : ℤ) else 0) -
    (if T.joined {k | k ≠ i} (T.head i) 0 then 1 else 0) = 0) ↔ _
  split_ifs <;> simp_all

theorem laminar : Laminar := by
  intro r n T P tree
  refine ⟨nesting tree,?_⟩
  intro i j
  simp only [Matrix.map_apply,Int.coe_castRingHom,pathMatrix,crosses,away tree]
  by_cases h : T.joined {k | k ≠ i} (T.head i) (P.head j) <;>
    by_cases t : T.joined {k | k ≠ i} (T.head i) (P.tail j) <;>
    by_cases z : T.joined {k | k ≠ i} (T.head i) 0 <;> simp [h,t,z]

end GroupOptimization.GeneralDeltaIP.PathHit
