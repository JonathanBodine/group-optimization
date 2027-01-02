import Challenges.DeltaModularIP.Shared.SumTrees
import GroupOptimization.DeltaModularIP.ApproximationThroughSignedGraphs.Definitions

noncomputable section

namespace GroupOptimization.DeltaModularIP

open Matrix Module GroupSFM.Machine
open scoped Classical
open Approx

section Comparison

open Shared

variable {b l n r : ℕ} (T : Assembly.Rooted b l)

def treeWithTUBranches_aux_graph : SimpleGraph (Fin b) where
  Adj x y := ∃ j, (T.parent j = x ∧ T.child j = y) ∨ (T.child j = x ∧ T.parent j = y)
  symm := by
    constructor
    rintro _ _ ⟨j, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · exact ⟨j, .inr ⟨rfl,rfl⟩⟩
    · exact ⟨j, .inl ⟨rfl,rfl⟩⟩
  loopless := by
    constructor
    rintro x ⟨j, ⟨hx, hy⟩ | ⟨hx, hy⟩⟩
    · exact T.outside j ((hy.trans hx.symm) ▸ T.inside j)
    · exact T.outside j ((hx.trans hy.symm) ▸ T.inside j)

theorem treeWithTUBranches_aux_propagate (P : Fin b → Prop)
    (step : ∀ i, P (T.parent i) ↔ P (T.child i)) {x} (hx : P x) : ∀ y, P y := by
  apply T.connected P _ step
  by_contra hn
  exact T.connected (fun v ↦ ¬P v) hn (fun i ↦ (step i).not) x hx

private theorem treeWithTUBranches_aux_edge (i) :
    (treeWithTUBranches_aux_graph T).Adj (T.parent i) (T.child i) :=
  ⟨i, .inl ⟨rfl,rfl⟩⟩

theorem treeWithTUBranches_aux_cut (j) (x y : Fin b) :
    ((treeWithTUBranches_aux_graph T).deleteEdges {s(T.parent j,T.child j)}).Reachable x y ↔
      (x ∈ T.branch j ↔ y ∈ T.branch j) := by
  let G := (treeWithTUBranches_aux_graph T).deleteEdges {s(T.parent j,T.child j)}
  constructor
  · rintro ⟨w⟩
    induction w with
    | nil => rfl
    | @cons u v _ edge _ ih =>
      apply Iff.trans _ ih
      rw [SimpleGraph.deleteEdges_adj] at edge
      have he := edge.2
      rcases edge.1 with ⟨i, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
      · exact T.cut j i (by rintro rfl; exact he rfl)
      · exact (T.cut j i (by rintro rfl; exact he Sym2.eq_swap)).symm
  intro same
  have live (i) (ne : j ≠ i) : G.Reachable (T.parent i) (T.child i) := by
    apply SimpleGraph.Adj.reachable
    rw [SimpleGraph.deleteEdges_adj]
    refine ⟨treeWithTUBranches_aux_edge T i, ?_⟩
    intro he
    change s(T.parent i,T.child i) = s(T.parent j,T.child j) at he
    have h := T.cut j i ne
    rcases Sym2.eq_iff.mp he with ⟨a,b⟩ | ⟨a,b⟩ <;> rw [a,b] at h <;>
      simp [T.inside j, T.outside j] at h
  have inside : ∀ u, u ∈ T.branch j → G.Reachable (T.child j) u := by
    refine treeWithTUBranches_aux_propagate T (fun u ↦ u ∈ T.branch j → G.Reachable (T.child j) u)
      ?_ (x := T.child j) (fun _ ↦ .refl _)
    intro i
    by_cases e : j = i
    · subst i
      exact iff_of_true (fun h ↦ (T.outside j h).elim) (fun _ ↦ .refl _)
    exact ⟨fun h a ↦ (h ((T.cut j i e).mpr a)).trans (live i e),
      fun h a ↦ (h ((T.cut j i e).mp a)).trans (live i e).symm⟩
  have outside : ∀ u, u ∉ T.branch j → G.Reachable (T.parent j) u := by
    refine treeWithTUBranches_aux_propagate T (fun u ↦ u ∉ T.branch j → G.Reachable (T.parent j) u)
      ?_ (x := T.parent j) (fun _ ↦ .refl _)
    intro i
    by_cases e : j = i
    · subst i
      exact iff_of_true (fun _ ↦ .refl _) (fun h ↦ (h (T.inside j)).elim)
    exact ⟨fun h a ↦ (h (mt (T.cut j i e).mp a)).trans (live i e),
      fun h a ↦ (h (mt (T.cut j i e).mpr a)).trans (live i e).symm⟩
  by_cases hx : x ∈ T.branch j
  · exact (inside x hx).symm.trans (inside y (same.mp hx))
  exact (outside x hx).symm.trans (outside y (mt same.mpr hx))

private theorem treeWithTUBranches_aux_isTree : (treeWithTUBranches_aux_graph T).IsTree := by
  constructor
  · apply (SimpleGraph.connected_iff_exists_forall_reachable _).mpr
    refine ⟨T.root, T.connected _ (.refl _) ?_⟩
    intro i
    have e := (treeWithTUBranches_aux_edge T i).reachable
    exact ⟨fun h ↦ h.trans e, fun h ↦ h.trans e.symm⟩
  · apply SimpleGraph.isAcyclic_iff_forall_adj_isBridge.mpr
    rintro _ _ ⟨i, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · rw [SimpleGraph.isBridge_iff, treeWithTUBranches_aux_cut]
      simp [T.inside, T.outside]
    · rw [Sym2.eq_swap, SimpleGraph.isBridge_iff, treeWithTUBranches_aux_cut]
      simp [T.inside, T.outside]

open GroupSFM GroupConstrainedIP GroupConstrainedIP.Certificates TrimodularIP.Program

def treeWithTUBranches_aux_tree (S : SignedSumTree n b l) : ComparisonTree n b :=
  ⟨treeWithTUBranches_aux_graph S.tree, treeWithTUBranches_aux_isTree S.tree, fun e ↦ (S.real e).1⟩

section Incident

variable {k : ℕ} {S : SignedSumTree n b l} {c : Fin b}

/-- The incident edges are numbered by their opposite endpoints. -/
structure treeWithTUBranches_aux_fan (S : SignedSumTree n b l) (c : Fin b) (k : ℕ) where
  u : Fin k ≃ (treeWithTUBranches_aux_tree S).graph.neighborSet c
  j : Fin k → Fin l
  s : Fin k → Bool
  near : ∀ i, endpoint S.tree (j i) (!(s i)) = c
  far : ∀ i, endpoint S.tree (j i) (s i) = (u i).val

variable (F : treeWithTUBranches_aux_fan S c k)

theorem absorbingCenterPorts_aux_glue {D : Ports n k} (part : D.Partition)
    (z : D.Center → ZMod 2) (w : ∀ j, D.Side j → ZMod 2) :
    ∃ x : Fin n → ZMod 2, (∀ e : D.E₀, x e = z (.inl e)) ∧
      ∀ j (e : D.X j), x e = w j (.inl e) := by
  have make (e : Fin n) : ∃ t : ZMod 2, (∀ h : e ∈ D.E₀, t = z (.inl ⟨e,h⟩)) ∧
      ∀ j (h : e ∈ D.X j), t = w j (.inl ⟨e,h⟩) := by
    by_cases he : e ∈ ⋃ j, D.X j
    · obtain ⟨j, hj⟩ := Set.mem_iUnion.mp he
      refine ⟨w j (.inl ⟨e,hj⟩), fun h ↦ ?_, fun i hi ↦ ?_⟩
      · rw [part.2] at h
        exact (h he).elim
      have eq : j = i := by
        by_contra hn
        exact Set.disjoint_left.mp (part.1 hn) hj hi
      subst i
      rfl
    · have hc : e ∈ D.E₀ := by rw [part.2]; exact he
      exact ⟨z (.inl ⟨e,hc⟩), fun _ ↦ rfl, fun i hi ↦ (he (Set.mem_iUnion.mpr ⟨i,hi⟩)).elim⟩
  choose x hx using make
  exact ⟨x, fun e ↦ (hx e).1 e.property, fun i e ↦ (hx e).2 i e.property⟩

end Incident

section Centers

open Finset Subdivision

variable {m v k : ℕ} {G : Polyhedra.Digraph v m} {A : Matrix (Fin r) (Fin m) ℤ}
    {S : SignedSumTree n b l} {c : Fin b} (F : treeWithTUBranches_aux_fan S c k)

theorem approximationBySignedIncidence_aux_cut {E : Type} (H : Graph E) :
    H.cut = tension (ZMod 2) H.left H.right := by
  ext x
  rw [Graph.cut, row₂, Submodule.mem_span_range_iff_exists_fun, tension, LinearMap.mem_range]
  have eq (p : Fin H.vertices → ZMod 2) : ∑ i, p i •
      ((Matrix.of fun u f ↦ (if H.left f = u then (1 : ℤ) else 0) +
        if H.right f = u then 1 else 0).map (Int.castRingHom (ZMod 2))).row i =
      diff (ZMod 2) H.left H.right p := by
    ext f
    simp [Finset.sum_apply, mul_add, sum_add_distrib, diff]
    generalize p (H.left f) = u
    generalize p (H.right f) = v
    exact (by decide : ∀ u v : ZMod 2, u + v = v - u) u v
  simp only [eq]

end Centers
end Comparison
end GroupOptimization.DeltaModularIP
end
