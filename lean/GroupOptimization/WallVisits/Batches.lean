module

public import GroupOptimization.WallVisits.Positions
import all GroupOptimization.Digraph.OrderedTraversalFence

/-!
# The longitudinal intervals cut out by traversal batches

Each cluster may take the full interval of every line between its
extreme contacts with the current batch. This slightly enlarges the
clusters of Claim C.A without changing their designated terminals.
-/

noncomputable section

namespace GroupOptimization.WallBridge.Visits

open DirectedPaths FenceTraversals

public structure Arrangement {V : Type*} (D : Digraph V) (s l : ℕ) where
  L : Linkage D (lines s l)
  T : Linkage D (amount s l)
  ordered : OrderedTraversals L T
  touched : ∀ j, T.UsesVertex (L.paths j).start ∧ T.UsesVertex (L.paths j).finish

namespace Arrangement

variable {V : Type*} {D : Digraph V} {s l : ℕ} (A : Arrangement D s l)

@[expose] public def host := A.L.arcGraph ⊔ A.T.arcGraph

@[expose] public def walk (i : Fin l) (t : Fin (batch s l)) := A.T.paths (slot i t)

@[expose] public def area (i : Fin l) := {v | ∃ t, v ∈ (A.walk i t).verts}

variable [DecidableEq V]

@[expose] public def cut (i : Fin l) (j : Fin (lines s l)) :
    Ends (A.L.paths j) (A.area i) := by
  apply Classical.choice
  apply extremes
  let t : Fin (batch s l) := ⟨0,Nat.succ_pos _⟩
  obtain ⟨x,hx,ht⟩ := A.ordered.1 j (slot i t)
  exact ⟨x,hx,t,ht⟩

@[expose] public def seg (i : Fin l) (j : Fin (lines s l)) :=
  {v | v ∈ (A.L.paths j).verts ∧
    rank (A.L.paths j) (A.cut i j).low ≤ rank (A.L.paths j) v ∧
    rank (A.L.paths j) v ≤ rank (A.L.paths j) (A.cut i j).high}

@[expose] public def block (i : Fin l) := A.area i ∪ {v | ∃ j, v ∈ A.seg i j}

public theorem ordered_cut (i : Fin l) (j : Fin (lines s l)) :
    rank (A.L.paths j) (A.cut i j).low ≤ rank (A.L.paths j) (A.cut i j).high :=
  ((A.cut i j).bounds _ (A.cut i j).left (A.cut i j).first).2

public theorem low_mem (i : Fin l) (j : Fin (lines s l)) : (A.cut i j).low ∈ A.seg i j :=
  ⟨(A.cut i j).left,le_rfl,A.ordered_cut i j⟩

public theorem high_mem (i : Fin l) (j : Fin (lines s l)) : (A.cut i j).high ∈ A.seg i j :=
  ⟨(A.cut i j).right,A.ordered_cut i j,le_rfl⟩

public theorem earlier {i k : Fin l} (h : i < k) (j : Fin (lines s l)) :
    rank (A.L.paths j) (A.cut i j).high < rank (A.L.paths j) (A.cut k j).low := by
  obtain ⟨t,ht⟩ := (A.cut i j).last
  obtain ⟨u,hu⟩ := (A.cut k j).first
  exact ordered_pos (A.ordered.2 j _ _ (before h t u)) (A.cut i j).right (A.cut k j).left ht hu

public theorem restrict {v : V} {i : Fin l} {j : Fin (lines s l)}
    (hv : v ∈ A.block i) (hl : v ∈ (A.L.paths j).verts) : v ∈ A.seg i j := by
  rcases hv with h|⟨k,h⟩
  · exact ⟨hl,(A.cut i j).bounds v hl h⟩
  exact unique_row A.L h.1 hl ▸ h

public theorem disjoint : Pairwise fun i k ↦ Disjoint (A.block i) (A.block k) := by
  intro i k h
  apply Set.disjoint_left.mpr
  intro v hi hk
  have outside (j : Fin (lines s l)) (hl : v ∈ (A.L.paths j).verts) : False := by
    obtain ⟨_,ha,hb⟩ := A.restrict hi hl
    obtain ⟨_,hc,hd⟩ := A.restrict hk hl
    rcases h.lt_or_gt with ht|ht
    · exact (A.earlier ht j).not_ge (hc.trans hb)
    · exact (A.earlier ht j).not_ge (ha.trans hd)
  rcases hi with ⟨t,ht⟩|⟨j,hj⟩
  · rcases hk with ⟨u,hu⟩|⟨j,hj⟩
    · exact h (unique (unique_row A.T ht hu)).1
    exact outside _ hj.1
  exact outside _ hj.1

public theorem first (hl : 0 < l) (j : Fin (lines s l)) :
    (A.cut ⟨0,hl⟩ j).low = (A.L.paths j).start := by
  obtain ⟨t,ht⟩ := (A.touched j).1
  obtain ⟨i,a,rfl⟩ := occupy (n := l) (b := batch s l) t
  have he := ((A.cut i j).bounds _ (start_mem _) ⟨a,ht⟩).1
  have h₀ : i = ⟨0,hl⟩ := by
    by_contra hn
    have hs : (⟨0,hl⟩ : Fin l) < i := lt_of_le_of_ne (Nat.zero_le _) (Ne.symm hn)
    exact (A.earlier hs j).not_ge (he.trans (earliest (A.cut _ _).right))
  subst i
  exact rank_injective (A.cut _ _).left (start_mem _) (le_antisymm he (earliest (A.cut _ _).left))

public theorem last (hl : 0 < l) (j : Fin (lines s l)) :
    (A.cut ⟨l-1,by omega⟩ j).high = (A.L.paths j).finish := by
  obtain ⟨t,ht⟩ := (A.touched j).2
  obtain ⟨i,a,rfl⟩ := occupy (n := l) (b := batch s l) t
  have he := ((A.cut i j).bounds _ (finish_mem _) ⟨a,ht⟩).2
  have h₀ : i = ⟨l-1,Nat.sub_lt hl (by decide)⟩ := by
    by_contra hn
    have hs : i < (⟨l-1,by omega⟩ : Fin l) := lt_of_le_of_ne (Nat.le_sub_one_of_lt i.isLt) hn
    exact (A.earlier hs j).not_ge ((latest (A.cut _ _).left).trans he)
  subst i
  exact rank_injective (A.cut _ _).right (finish_mem _) (le_antisymm (latest (A.cut _ _).right) he)

end Arrangement
end GroupOptimization.WallBridge.Visits
