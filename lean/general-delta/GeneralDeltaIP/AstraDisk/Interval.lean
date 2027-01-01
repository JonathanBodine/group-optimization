import GeneralDeltaIP.AstraDisk.FullContour

/-! # Identifying the open interval between a pair of ports -/

set_option autoImplicit false
noncomputable section
namespace GroupOptimization.GeneralDeltaIP.Astra.Disk

open Set Function Relations
open scoped Classical

namespace Book

variable {E V F : Type} {a b : E → V} {c d : E → F}
    {P : Set V} {x : F} {s t : Record E F} {i j : Port E}
    {L M N : List (Record E F)} {A B C : List (Port E)}

lemma marked_pos (h : (names (L ++ s :: M)).Nodup) :
    loc (names (L ++ s :: M)) s.key = L.length := by
  simp only [names,List.map_append,List.map_cons] at h ⊢
  have no : s.key ∉ L.map Mark.key := fun m ↦
    (List.nodup_append.mp h).2.2 _ m _ List.mem_cons_self rfl
  rw [loc_single no,List.length_map]

lemma mark_pair (h : (names L).Nodup) (m : i ∈ names L) (k : j ∈ names L)
    (lt : loc (names L) i < loc (names L) j) :
    ∃ A s B t C, L = A ++ s :: (B ++ t :: C) ∧ s.key = i ∧ t.key = j := by
  obtain ⟨s,hs,rfl⟩ := List.mem_map.mp m
  obtain ⟨A,M,rfl⟩ := List.mem_iff_append.mp hs
  rw [marked_pos h] at lt
  simp only [names,List.map_append,List.map_cons,List.mem_append,List.mem_cons] at k
  have no : j ∉ A.map Mark.key := by
    intro n
    simp only [names,List.map_append,List.map_cons,loc_left n] at lt
    have l := loc_mem n
    rw [List.length_map] at l
    omega
  have ne : j ≠ s.key := by
    rintro rfl
    rw [marked_pos h] at lt
    omega
  obtain ⟨t,ht,e⟩ := List.mem_map.mp ((k.resolve_left no).resolve_left ne)
  obtain ⟨B,C,rfl⟩ := List.mem_iff_append.mp ht
  exact ⟨A,s,B,t,C,rfl,rfl,e⟩

def middle (W : List (Port E)) (i j : Port E) :=
  {p | loc W i < loc W p ∧ loc W p < loc W j}

lemma located (h : (names (L ++ s :: (M ++ t :: N))).Nodup)
    {p} (m : p ∈ names (L ++ s :: (M ++ t :: N))) :
    p ∈ used M ↔ p ∈ middle (names (L ++ s :: (M ++ t :: N))) s.key t.key := by
  have endpos : loc (names (L ++ s :: (M ++ t :: N))) t.key = (L ++ s :: M).length := by
    have eq : L ++ s :: (M ++ t :: N) = (L ++ s :: M) ++ t :: N := by simp
    rw [eq] at h ⊢
    exact marked_pos h
  rw [← used_map]
  unfold middle
  simp only [mem_ofPred_eq,marked_pos h,endpos,List.length_append,List.length_cons]
  simp only [names,List.map_append,List.map_cons] at h m ⊢
  by_cases l : p ∈ L.map Mark.key
  · have no : p ∉ M.map Mark.key := fun n ↦
      (List.nodup_append.mp h).2.2 _ l _ (List.mem_cons_of_mem _ (List.mem_append_left _ n)) rfl
    have b := loc_mem l
    rw [List.length_map] at b
    rw [loc_left l]
    exact iff_of_false no (fun p ↦ by omega)
  rw [loc_right l,List.length_map]
  obtain ⟨not,nd⟩ := List.nodup_cons.mp (List.nodup_append.mp h).2.1
  by_cases a : p = s.key
  · subst p
    have no : s.key ∉ M.map Mark.key := fun n ↦ not (List.mem_append_left _ n)
    simp [no,loc]
  have e : loc (s.key :: (M.map Mark.key ++ t.key :: N.map Mark.key)) p =
      1 + loc (M.map Mark.key ++ t.key :: N.map Mark.key) p :=
    loc_right (A := [s.key]) (by simp [a])
  rw [e]
  by_cases b : p ∈ M.map Mark.key
  · have c := loc_mem b
    rw [List.length_map] at c
    rw [loc_left b]
    exact iff_of_true b (by omega)
  rw [loc_right b,List.length_map]
  exact iff_of_false b (fun p ↦ by omega)

end Book

end GroupOptimization.GeneralDeltaIP.Astra.Disk
