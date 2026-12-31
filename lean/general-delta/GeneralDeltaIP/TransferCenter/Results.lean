import GeneralDeltaIP.TransferCenter.Counts
import GeneralDeltaIP.TransferCenter.Paths
import GeneralDeltaIP.FenceBridge.Results

/-! # Transferring an anchor through the two endpoint linkages

Each deleted physical site costs at most four connections at each
end, and may hit two paths directly. Paths with all three guarantees
lie inside the center by closure under directed walks.
-/

namespace GroupOptimization.GeneralDeltaIP.Flow

open DirectedPaths Finset
open scoped Classical

private theorem start_inj {U : Type} {D : Digraph U} {n : ℕ} (P : Linkage D n) :
    Function.Injective (fun i ↦ (P.paths i).start) := by
  intro i j eq
  by_contra ne
  have mem : (P.paths i).start ∈ (P.paths j).verts := by
    rw [show (P.paths i).start = (P.paths j).start from eq]
    exact List.head_mem _
  exact P.disjoint ne (List.head_mem _) mem

private theorem endpoint_bound {U : Type} [DecidableEq U] {D : Digraph U} {r s : ℕ} (Q : Linkage D r)
    (T : Finset U) (d : Fin s ↪ Fin r) (p : Fin s → U)
    (mem : ∀ i, p i ∈ (Q.paths (d i)).verts) :
    (univ.filter (fun i ↦ p i ∉ T)).card ≤
      (univ.filter (fun j ↦ ∃ x ∈ (Q.paths j).verts, x ∉ T)).card := by
  exact card_le_card_of_injOn d (fun i hi ↦
    mem_filter.mpr ⟨mem_univ _, _, mem i, (mem_filter.mp hi).2⟩) d.injective.injOn

theorem transferCenter {I V : Type} [Fintype V] {f : I → Dart V} {R : Finset V}
    {D : Digraph (State V)} {s r b c : ℕ} (sub : D ≤ inside f R)
    (P : Linkage D s) (Q : Linkage D r) (anchor : Anchored f R b c Q)
    (e d : Fin s ↪ Fin r)
    (top : TransferTwo D (univ.image (fun i ↦ (Q.paths (d i)).start)) P.starts)
    (bot : TransferTwo D P.ends (univ.image (fun i ↦ (Q.paths (e i)).finish))) :
    Anchored f R b (2*c+10) P := by
  intro X small T center
  have budget := anchor X small T center
  let F := univ.filter fun i ↦ ¬ ∃ x ∈ T, WalkAvoiding D x (P.paths i).start (both X)
  let B := univ.filter fun i ↦ ¬ ∃ y ∈ T, WalkAvoiding D (P.paths i).finish y (both X)
  let H := univ.filter fun i ↦ ¬ (P.paths i).toDirWalk.Avoids (both X)
  have front : F.card ≤ c*X.card + 2*(both X).card := by
    refine (Access.forward (D := D) (both X) T
      (a := fun i ↦ (Q.paths (d i)).start) (b := fun i ↦ (P.paths i).start)
      ((start_inj Q).comp d.injective) (top _)).trans ?_
    exact Nat.add_le_add_right ((endpoint_bound Q T d _ (fun i ↦
      List.head_mem (Q.paths (d i)).nonempty)).trans budget) _
  have back : B.card ≤ c*X.card + 2*(both X).card := by
    have inj : Function.Injective (fun i ↦ (P.paths i).finish) := by
      intro i j eq
      by_contra ne
      have mem : (P.paths i).finish ∈ (P.paths j).verts := by
        rw [show (P.paths i).finish = (P.paths j).finish from eq]
        exact List.getLast_mem _
      exact P.disjoint ne (List.getLast_mem _) mem
    refine (Access.backward (D := D) (both X) T (b := fun i ↦ (Q.paths (e i)).finish)
      inj (bot _)).trans ?_
    exact Nat.add_le_add_right ((endpoint_bound Q T e _ (fun i ↦
      List.getLast_mem (Q.paths (e i)).nonempty)).trans budget) _
  have hit : H.card ≤ (both X).card := Access.hits P _
  have cover : (univ.filter (fun i ↦ ∃ x ∈ (P.paths i).verts, x ∉ T)) ⊆ F ∪ B ∪ H := by
    intro i hi
    obtain ⟨_, v, hv, out⟩ := mem_filter.mp hi
    by_contra missing
    simp only [F, B, H, mem_union, mem_filter, mem_univ, true_and, not_or, not_not] at missing
    exact out (Access.through sub center (P.paths i) missing.1.1 missing.1.2 missing.2 v hv)
  have size : (both X).card = X.card*2 := by simp [both]
  refine (card_le_card cover).trans ((card_union_le _ _).trans ?_)
  have := card_union_le F B
  rw [Nat.add_mul, Nat.mul_assoc]
  omega

end GroupOptimization.GeneralDeltaIP.Flow
