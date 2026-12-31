import GeneralDeltaIP.MarkInnerTest.Shore

/-! # Three units are needed to separate a mark from the exterior

Without dropping the old boundary, the separator bounds the whole
boundary of the reachable shore. After a drop, adjoining the old shore
shows that the new mark would cost less than two vertices.
-/

namespace GroupOptimization.GeneralDeltaIP.Mark

open Finset
open scoped Classical

namespace LocalTest

variable {ι C V : Type} [Fintype C] {e : C → Fin 3 → ι}
  {G : Ends ι V} {c : C} {S L : Set ι}

theorem whole (clean : Clean e univ L) (single : side e univ L = {c})
    (left : Set.range (e c) ⊆ S) (right : S ⊆ L) :
    Clean e univ S ∧ side e univ S = {c} := by
  have eq (d : C) (j) : e d j ∈ S ↔ d = c := by
    constructor
    · intro h
      have mem : d ∈ side e univ L :=
        mem_filter.mpr ⟨mem_univ _,(clean d (mem_univ _) j).mp (right h)⟩
      rwa [single,mem_singleton] at mem
    rintro rfl
    exact left ⟨_,rfl⟩
  refine ⟨fun d _ i ↦ (eq d i).trans (Thinning.votes_iff (eq d)).symm,?_⟩
  ext d
  simp [side,Thinning.votes_iff (eq d)]

theorem lower [Fintype ι] {a : C → Fin 3 → V} {cog : Bool} (net : Network G cog e a)
    (single : side e univ S = {c}) : 3 ≤ width G S := by
  have h := net.lower S
  have part := Thinning.partition e univ S
  rw [single,card_singleton,card_univ] at part
  rw [single,card_singleton] at h
  have := net.many
  omega

end LocalTest

open LocalTest

theorem innerTest : InnerTest := by
  intro ι V C _ _ _ G cog e a s Y F T L c hs large net pool _ sub hc X A drop size start _
    stop avoid closed
  have mem := sub hc
  obtain ⟨clean,single,dis,_⟩ := pool.pieces c mem
  have mark : Set.range (e c) ⊆ L c := by
    have h : c ∈ side e univ (L c) := single.symm ▸ mem_singleton_self c
    rintro _ ⟨j,rfl⟩
    exact (clean c (mem_univ _) j).mpr (mem_filter.mp h).2
  let S := shore G Y (L c) (e c) A
  have edge : border G S ⊆ X ∪ (A ∩ border G Y) :=
    limited (net.form c) mark dis start stop closed
  obtain ⟨ok,eq⟩ := whole (S := S) clean single Set.subset_union_left
    (fun _ h ↦ h.elim (fun z ↦ mark z) (fun z ↦ z.1.1))
  cases drop with
  | false =>
    have bound : width G S ≤ X.ncard := by
      refine Set.ncard_le_ncard ?_
      exact fun _ h ↦ (edge h).resolve_right (fun z ↦ Set.disjoint_left.mp (avoid rfl) z.1 z.2)
    exact size.not_ge ((lower net eq).trans (bound.trans (Nat.le_add_right ..)))
  | true =>
    obtain ⟨good,union⟩ := Thinning.clean_union pool.clean ok
    rw [eq] at union
    have small : minority e (Y ∪ S) := by
      unfold minority
      rw [union]
      have := card_union_le (side e univ Y) ({c} : Finset C)
      rw [card_singleton] at this
      have := pool.small
      omega
    have gain := pool.protect _ Set.subset_union_left good small 1 (by omega)
      (card_pos.mpr ⟨c,mem_inter.mpr ⟨mem,by simp [union]⟩⟩)
    have bound : width G (Y ∪ S) ≤ width G Y + X.ncard :=
      (Set.ncard_le_ncard (combined edge)).trans (Set.ncard_union_le ..)
    simp at size
    omega

end GroupOptimization.GeneralDeltaIP.Mark
