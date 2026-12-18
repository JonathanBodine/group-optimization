module

public import GroupOptimization.WallVisits.Panels

/-!
# Linking the consecutive batches

The connecting paths use the actual intervals between successive
batches on the shared assigned lines. Their internal vertices are
outside all batch intervals on those lines, hence outside every cluster.
-/

@[expose] public section

noncomputable section

namespace GroupOptimization.WallBridge.Visits.Arrangement

open DirectedPaths

variable {V : Type*} [DecidableEq V] {D : Digraph V} {s l : ℕ}
    {A : Arrangement D s l} {i : Fin l}

theorem next_val (h : i.val+1 < l) : (after i).val = i.val+1 := Nat.mod_eq_of_lt h

theorem next_index (h : i.val+1 < l) : (after i).castSucc = i.succ := Fin.ext (next_val h)

theorem next_gt (h : i.val+1 < l) : i < after i := by
  rw [Fin.lt_def,next_val h]
  exact Nat.lt_succ_self _

theorem high_max (A : Arrangement D s l) {j k : Fin l} (h : j ≤ k)
    (p : Fin (lines s l)) :
    rank (A.L.paths p) (A.cut j p).high ≤ rank (A.L.paths p) (A.cut k p).high := by
  rcases h.eq_or_lt with rfl|ht
  · exact le_rfl
  exact (A.earlier ht p).le.trans (A.ordered_cut _ _)

theorem low_min (A : Arrangement D s l) {j k : Fin l} (h : j ≤ k)
    (p : Fin (lines s l)) :
    rank (A.L.paths p) (A.cut j p).low ≤ rank (A.L.paths p) (A.cut k p).low := by
  rcases h.eq_or_lt with rfl|ht
  · exact le_rfl
  exact (A.ordered_cut _ _).trans (A.earlier ht p).le

namespace Assignment

variable (F : A.Assignment) (i : Fin l) (h : i.val+1 < l)

include h in
theorem bridge (a : Fin s) :
    let j := F.e i.succ a
    ∃ Q : DirPath A.host, Q.start = (A.cut i j).high ∧ Q.finish = (A.cut (after i) j).low ∧
      Q.IsSubpath (A.L.paths j) ∧ ∀ v ∈ Q.verts.tail.dropLast,
        rank (A.L.paths j) (A.cut i j).high < rank (A.L.paths j) v ∧
        rank (A.L.paths j) v < rank (A.L.paths j) (A.cut (after i) j).low :=
  slice A.L (H := A.host) le_sup_left (F.e i.succ a)
  (A.cut i _).right (A.cut (after i) _).left (A.earlier (next_gt h) _)

def connector : Linkage A.host s where
  paths a := (F.bridge i h a).choose
  disjoint a b hab v ha hb := by
    have h₁ := (F.bridge i h a).choose_spec.2.2.1.sublist.subset ha
    have h₂ := (F.bridge i h b).choose_spec.2.2.1.sublist.subset hb
    exact hab (F.line_eq h₁ h₂).2

theorem empty_gap (a : Fin s) (k : Fin l) (v : V)
    (hv : v ∈ ((F.connector i h).paths a).verts.tail.dropLast) :
    v ∉ A.block k := by
  let j := F.e i.succ a
  obtain ⟨_,_,hs,hh⟩ := (F.bridge i h a).choose_spec
  have ht := hh v hv
  have hl := hs.sublist.subset (List.mem_of_mem_tail (List.mem_of_mem_dropLast hv))
  intro hm
  have hk := A.restrict hm hl
  by_cases he : k ≤ i
  · exact ht.1.not_ge (hk.2.2.trans (A.high_max he j))
  have h' : after i ≤ k := by rw [Fin.le_def,next_val h]; omega
  exact ht.2.not_ge ((A.low_min h' j).trans hk.2.1)

theorem disjoint_gap (k : Fin l) (h' : k.val+1 < l) (hne : i ≠ k)
    (v : V) (hv : (F.connector i h).UsesVertex v) :
    ¬ (F.connector k h').UsesVertex v := by
  obtain ⟨a,ha⟩ := hv
  rintro ⟨b,hb⟩
  have h₁ := (F.bridge i h a).choose_spec.2.2.1.sublist.subset ha
  have h₂ := (F.bridge k h' b).choose_spec.2.2.1.sublist.subset hb
  exact hne (Fin.succ_injective _ (F.line_eq h₁ h₂).1)

def chain [Fintype V] : Chain A.host s l where
  cluster j := (F.panel j).cluster
  distinct := A.disjoint
  link j g := F.connector j (g.resolve_left (by decide))
  from_out j g := Finset.image_congr (fun a _ ↦ (F.bridge j (g.resolve_left (by decide)) a).choose_spec.1)
  to_in j g := by
    have h' := g.resolve_left (by decide)
    exact Finset.image_congr (fun a _ ↦ (F.bridge j h' a).choose_spec.2.1.trans
      (congrArg (fun r ↦ (A.cut (after j) (F.e r a)).low) (next_index h').symm))
  avoids j g := F.empty_gap j (g.resolve_left (by decide))
  separate j g k g' := F.disjoint_gap j (g.resolve_left (by decide)) k (g'.resolve_left (by decide))

end Assignment
end GroupOptimization.WallBridge.Visits.Arrangement
