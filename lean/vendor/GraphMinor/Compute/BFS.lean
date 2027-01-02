-- Trimmed from upstream commit 6b9cb9dd for this release.
module

public import GraphMinor.Compute.Graph
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

/-!
# Breadth-First Search and Connected Components on the Word RAM

This file implements breadth-first search (`bfsProg`) and connected components
(`connectedComponentsProg`) on finite graphs `G : SimpleGraph (Fin n)` represented by adjacency
lists `(a_start, a_end, a_entries)`, and proves their total correctness and `O(n + m)` time
bounds.
-/

@[expose] public section

namespace GraphMinor.Compute

open scoped BigOperators

/-! ### Combinatorial and Reachability Helpers -/

/-- Total number of directed adjacency-list entries `∑ u : Fin n, (lists u).length`. -/
def totalAdjEntries {n : ℕ} (lists : Fin n → List ℕ) : ℕ :=
  ∑ u : Fin n, (lists u).length

/-- The `Finset (Fin n)` of vertices whose `.1` value appears in `l : List ℕ`. -/
def listFinset (n : ℕ) (l : List ℕ) : Finset (Fin n) :=
  Finset.univ.filter (fun x : Fin n => x.1 ∈ l)

@[simp]
theorem mem_listFinset (n : ℕ) (l : List ℕ) (x : Fin n) :
    x ∈ listFinset n l ↔ x.1 ∈ l := by
  simp [listFinset]

theorem not_mem_listFinset_take_of_nodup {n : ℕ} {items : List ℕ} {headIdx : ℕ}
    (hno : items.Nodup) (hhead : headIdx < items.length) (hu : items[headIdx] < n) :
    (⟨items[headIdx], hu⟩ : Fin n) ∉ listFinset n (items.take headIdx) := by
  rw [mem_listFinset, List.mem_iff_getElem]
  rintro ⟨i, hi, heq⟩
  rw [List.getElem_take] at heq
  have hi_lt : i < headIdx := by
    rw [List.length_take] at hi
    omega
  have hne : i ≠ headIdx := by omega
  exact hne ((List.Nodup.getElem_inj_iff hno).mp heq)

theorem take_succ_append_eq {items extra : List ℕ} {headIdx : ℕ}
    (hhead : headIdx < items.length) :
    (items ++ extra).take (headIdx + 1) = items.take headIdx ++ [items[headIdx]] := by
  rw [List.take_append_of_le_length (by omega), List.take_add_one,
    List.getElem?_eq_getElem hhead, Option.toList_some]

theorem listFinset_take_succ_append {n : ℕ} {items extra : List ℕ} {headIdx : ℕ}
    (hhead : headIdx < items.length) (hu : items[headIdx] < n) :
    listFinset n ((items ++ extra).take (headIdx + 1)) =
      insert (⟨items[headIdx], hu⟩ : Fin n) (listFinset n (items.take headIdx)) := by
  ext x
  simp only [mem_listFinset, take_succ_append_eq hhead, List.mem_append, List.mem_singleton,
    Finset.mem_insert, Fin.ext_iff]
  tauto

theorem sdiff_listFinset_take_succ_append {n : ℕ} (C : Finset (Fin n))
    {items extra : List ℕ} {headIdx : ℕ}
    (hhead : headIdx < items.length) (hu : items[headIdx] < n) :
    C \ listFinset n ((items ++ extra).take (headIdx + 1)) =
      (C \ listFinset n (items.take headIdx)).erase ⟨items[headIdx], hu⟩ := by
  rw [listFinset_take_succ_append hhead hu]
  ext x
  simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase, not_or]
  tauto

/-- If `l` is a duplicate-free list of numbers `< n` and `v < n` is not in `l`, then `l.length < n`. -/
theorem length_lt_of_nodup_lt_not_mem {n v : ℕ} {l : List ℕ}
    (hno : l.Nodup) (hlt : ∀ x ∈ l, x < n) (hv : v < n) (hnot : v ∉ l) :
    l.length < n := by
  have hsub : l.toFinset ⊆ (Finset.range n).erase v := by
    intro x hx
    rw [List.mem_toFinset] at hx
    exact Finset.mem_erase.mpr ⟨fun h => hnot (h ▸ hx), Finset.mem_range.mpr (hlt x hx)⟩
  have hcard := Finset.card_le_card hsub
  rw [List.toFinset_card_of_nodup hno, Finset.card_erase_of_mem (Finset.mem_range.mpr hv),
    Finset.card_range] at hcard
  omega

theorem IsQueueHistory.of_eq {a : Arr} {r_head r_tail : Reg} {cap : ℕ}
    {items : List ℕ} {headIdx : ℕ} {s s' : State}
    (h : IsQueueHistory a r_head r_tail cap items headIdx s)
    (ha : s'.arrs a = s.arrs a)
    (hh : s'.regs r_head = s.regs r_head)
    (ht : s'.regs r_tail = s.regs r_tail) :
    IsQueueHistory a r_head r_tail cap items headIdx s' := by
  rcases h with ⟨ha_len, hle_cap, hhead, htail, hle, helem⟩
  exact ⟨by simpa [ha] using ha_len, hle_cap,
    by simpa [hh] using hhead, by simpa [ht] using htail,
    hle, fun i hi => by simpa [ha] using helem i hi⟩

/-! ### BFS Inner Step and Loop Programs -/

/-! ### Single-Source Breadth-First Search (`bfsProg`) -/

/-! ### Connected Components (`connectedComponentsProg`) -/

end GraphMinor.Compute
