import GeneralDeltaIP.AstraPlanar.Ride

/-! # Counting simple lifted cycles against attainable marks -/

set_option autoImplicit false
noncomputable section
namespace GroupOptimization.GeneralDeltaIP.Astra.Planar

open Finset Matrix GainGraphs GroupOptimization.GeneralDeltaIP.Flow
open scoped Classical

namespace Ride

variable {V I G : Type} {f : I → Pair V} {γ : I → G} {S T : Finset I}
  {x y : State V}

open Flow.Trail

lemma telescope {L : List (I × Bool)} (h : Follows (cover f γ) x L y) :
    ((L.map Prod.fst).map (changeAt f)).sum = atom x - atom y := by
  induction L generalizing x with
  | nil =>
    obtain rfl : x = y := h
    simp
  | cons e L ih =>
    obtain ⟨rfl,h⟩ := h
    simp only [List.map_cons,List.sum_cons,ih h,reading f γ e]
    abel

/-- The extraction in FlowTrail.Extract, with the generalized reading. -/
lemma simplePart (f : I → Pair V) (γ : I → G) (S : Finset I)
    (h : S.Nonempty) (eq : (∑ i ∈ S, changeAt f i) = 0) :
    ∃ C : SimpleCycle (cover f γ), (C.arcs.map Prod.fst).Nodup ∧
      (C.arcs.map Prod.fst).toFinset ⊆ S ∧
      ∑ i ∈ (C.arcs.map Prod.fst).toFinset, changeAt f i = 0 := by
  obtain ⟨e,a⟩ := h
  have rest : ∑ i ∈ S.erase e, changeAt f i = atom (f e).head - atom (f e).tail := by
    rw [← add_sum_erase _ _ a] at eq
    rw [eq_neg_of_add_eq_zero_right eq,changeAt,Pair.delta,neg_sub]
  obtain ⟨L,w,nd,sub⟩ := route f γ _ _ _ rest
  have W : Follows (cover f γ) (f e).tail ((e,true)::L) (f e).tail := ⟨rfl,w⟩
  obtain ⟨C,hs⟩ := Trail.subcycle _ W (by simp)
  have hnd : (C.arcs.map Prod.fst).Nodup := by
    apply List.Nodup.sublist (hs.map Prod.fst)
    refine List.nodup_cons.mpr ⟨?_,nd⟩
    intro bad
    obtain ⟨i,hi,h⟩ := List.mem_map.mp bad
    exact (mem_erase.mp (sub i hi)).1 h
  refine ⟨C,hnd,?_,?_⟩
  · intro i hi
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hi)
    rcases List.mem_cons.mp (hs.subset hj) with rfl|z
    · exact a
    exact (mem_erase.mp (sub j z)).2
  rw [List.sum_toFinset _ hnd,telescope C.follows,C.closed,sub_self]

/-- Retain the stronger intermediate bound in FlowTrail.Results. We
need the spare marks for all zero steps. -/
lemma count [AddCommGroup G] (f : I → Pair V) (γ : I → G) (S : Finset I)
    (h : Thin (changeAt f) γ S) (fl : (∑ i ∈ S, changeAt f i) = 0) :
    ∃ L : List (SimpleCycle (cover f γ)),
      L.length < (marks (changeAt f) γ S).card ∧
      ∀ w : I → ℤ, ((L.flatMap fun C ↦ C.arcs).map fun e ↦ w e.1).sum = ∑ i ∈ S, w i := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with rfl|ne
    · exact ⟨[],marks_pos _ _ _,fun _ ↦ by simp⟩
    obtain ⟨C,nd,sub,zero⟩ := simplePart f γ S ne fl
    let T := (C.arcs.map Prod.fst).toFinset
    have smaller : S \ T ⊂ S := by
      refine ⟨sdiff_subset,fun bad ↦ ?_⟩
      obtain ⟨j,hj⟩ := List.exists_mem_of_ne_nil C.arcs C.nonempty
      have hT : j.1 ∈ T := List.mem_toFinset.mpr (List.mem_map_of_mem hj)
      exact (mem_sdiff.mp (bad (sub hT))).2 hT
    have eq : ∑ i ∈ S \ T, changeAt f i = 0 := by
      rw [sum_sdiff_eq_sub sub,fl,zero,sub_zero]
    obtain ⟨L,le,w⟩ := ih _ smaller (h.hereditary sdiff_subset) eq
    refine ⟨C::L,?_,fun p ↦ ?_⟩
    · have := h.strict fl smaller
      rw [List.length_cons]
      omega
    rw [List.flatMap_cons,List.map_append,List.sum_append,w,sum_sdiff_eq_sub sub,
      List.sum_toFinset _ nd,List.map_map]
    simp [Function.comp_def]

end Ride

end GroupOptimization.GeneralDeltaIP.Astra.Planar
