module

public import GroupOptimization.WallVisits.Selection
import all GroupOptimization.Digraph.OrderedTraversalFence
import all GroupOptimization.EP.MinimalLinkageWall
import all GroupOptimization.EP.QuotientWallBridge

/-!
# Contact intervals and interior positions

The endpoints of the inclusive contact hull are actual contacts.
All subpath operations below use the original vertex order and have
analogues inside the exact arc graph of the chosen linkage.
-/

namespace GroupOptimization.WallBridge.Visits

open DirectedPaths FenceClosure FenceTraversals

variable {V : Type*} [DecidableEq V] {D H : Digraph V} {n : ℕ}
    {P : DirPath D} {x y : V}

/-- A vertex position on a path. Only used for vertices known to be on it. -/
@[expose] public def rank (P : DirPath D) (x : V) := P.verts.idxOf x

public theorem rank_injective (hx : x ∈ P.verts) (hy : y ∈ P.verts)
    (he : rank P x = rank P y) : x = y := pos_inj hx hy he

public theorem earliest (_hx : x ∈ P.verts) : rank P P.start ≤ rank P x := by
  change pos P P.start ≤ pos P x
  rw [start_pos]
  exact Nat.zero_le _

public theorem latest (hx : x ∈ P.verts) : rank P x ≤ rank P P.finish := by
  change pos P x ≤ pos P P.finish
  rw [finish_pos]
  exact Nat.le_sub_one_of_lt (List.idxOf_lt_length_of_mem hx)

public structure Ends (P : DirPath D) (A : Set V) where
  low : V
  high : V
  left : low ∈ P.verts
  right : high ∈ P.verts
  first : low ∈ A
  last : high ∈ A
  bounds : ∀ v ∈ P.verts, v ∈ A →
    rank P low ≤ rank P v ∧ rank P v ≤ rank P high

public theorem extremes (P : DirPath D) (A : Set V) (hit : ∃ v ∈ P.verts, v ∈ A) :
    Nonempty (Ends P A) := by
  obtain ⟨a,b,ha,hb,he⟩ := extremePositions P A hit
  refine ⟨⟨_,_,List.get_mem P.verts a,List.get_mem P.verts b,ha,hb,?_⟩⟩
  intro v hv h
  obtain ⟨t,rfl⟩ := List.mem_iff_get.mp hv
  change pos P _ ≤ pos P _ ∧ pos P _ ≤ pos P _
  rw [pos_get,pos_get,pos_get]
  exact he _ h

public theorem hull_endpoints {m : ℕ} {L J : Linkage D n} {C : Linkage D m}
    (h : IsContactHullFamily L C J) (i : Fin n) :
    C.UsesVertex (J.paths i).start ∧ C.UsesVertex (J.paths i).finish := by
  have hlo := ((h i).2 _).mp (start_mem _)
  have hhi := ((h i).2 _).mp (finish_mem _)
  obtain ⟨d,hd,_⟩ := infix_offset ((h i).1)
  obtain ⟨_,⟨v,hv,hc,h₁⟩,_⟩ := LinkageWall.hull_iff.mp hlo
  obtain ⟨_,_,u,hu,ht,h₂⟩ := LinkageWall.hull_iff.mp hhi
  have hvl := ((h i).2 v).mpr (hull_self hv hc)
  have hul := ((h i).2 u).mpr (hull_self hu ht)
  rw [hd _ hvl,hd _ (start_mem _)] at h₁
  rw [hd _ hul,hd _ (finish_mem _)] at h₂
  have he₁ : v = (J.paths i).start :=
    rank_injective hvl (start_mem _) (le_antisymm (Nat.le_of_add_le_add_left h₁) (earliest hvl))
  have he₂ : u = (J.paths i).finish :=
    rank_injective hul (finish_mem _) (le_antisymm (latest hul) (Nat.le_of_add_le_add_left h₂))
  exact ⟨he₁ ▸ hc,he₂ ▸ ht⟩

public theorem along {A : Set V} (L : Linkage D n) (h : L.arcGraph ≤ H) (i : Fin n)
    (hx : x ∈ (L.paths i).verts) (hy : y ∈ (L.paths i).verts)
    (ho : rank (L.paths i) x ≤ rank (L.paths i) y)
    (hs : ∀ v ∈ (L.paths i).verts,
      rank (L.paths i) x ≤ rank (L.paths i) v →
      rank (L.paths i) v ≤ rank (L.paths i) y → v ∈ A) : Through H A x y :=
  ⟨hs _ hx le_rfl ho,FenceTraversals.subreach ((castLink L h).paths i) (· ∈ A) hx hy ho hs⟩

/-- A true interior point lies strictly between the prescribed ends. -/
public theorem slice (L : Linkage D n) (h : L.arcGraph ≤ H) (i : Fin n)
    (hx : x ∈ (L.paths i).verts) (hy : y ∈ (L.paths i).verts)
    (ho : rank (L.paths i) x < rank (L.paths i) y) :
    ∃ Q : DirPath H, Q.start = x ∧ Q.finish = y ∧ Q.IsSubpath (L.paths i) ∧
      ∀ v ∈ Q.verts.tail.dropLast,
        rank (L.paths i) x < rank (L.paths i) v ∧ rank (L.paths i) v < rank (L.paths i) y := by
  let R := (castLink L h).paths i
  let a : Fin R.verts.length := ⟨_,List.idxOf_lt_length_of_mem hx⟩
  let b : Fin R.verts.length := ⟨_,List.idxOf_lt_length_of_mem hy⟩
  obtain ⟨Q,hs,h₁,h₂,he⟩ := slice_exact R a b ho.le
  have ha : Q.start = x := h₁.trans (lookup (P := R) hx)
  have hb : Q.finish = y := h₂.trans (lookup (P := R) hy)
  refine ⟨Q,ha,hb,hs,?_⟩
  intro v hv
  obtain ⟨hm,hl,hr⟩ := (he v).mp (List.mem_of_mem_tail (List.mem_of_mem_dropLast hv))
  have len : 2 ≤ Q.verts.length := by
    refine FenceTraversals.length_of_distinct _ (start_mem Q) (finish_mem Q) ?_
    rw [ha,hb]
    exact fun eq ↦ ho.ne (congrArg (rank (L.paths i)) eq)
  have hn := RootedWall.inner_ne Q len hv
  rw [ha,hb] at hn
  exact ⟨lt_of_le_of_ne hl (fun e ↦ hn.1 (rank_injective hm hx e.symm)),
    lt_of_le_of_ne hr (fun e ↦ hn.2 (rank_injective hm hy e))⟩

end GroupOptimization.WallBridge.Visits
