import GeneralDeltaChallenges.Mark
import GeneralDeltaIP.TangleClosure.Cut

/-! # Rounding a cut by majority on marked triples

The two coordinates voting for a side determine the third coordinate
there. Thus each new side is determined by its original side, even if
coordinates within a triple repeat.
-/

namespace GroupOptimization.GeneralDeltaIP.Mark

open Finset Binary Module
open scoped Classical

namespace Thinning

variable {ι C : Type} {e : C → Fin 3 → ι} {M : Finset C} {S T : Set ι}
    {B : Submodule (ZMod 2) (ι → ZMod 2)}

theorem votes_compl (v : Fin 3 → ι) (S : Set ι) : votes v Sᶜ ↔ ¬ votes v S := by
  simp only [votes,Set.mem_compl_iff]
  tauto

theorem votes_iff {v : Fin 3 → ι} {q : Prop} (h : ∀ i, v i ∈ S ↔ q) :
    votes v S ↔ q := by simp [votes,h]

theorem side_eq (h : ∀ c ∈ M, votes (e c) T ↔ votes (e c) S) :
    side e M T = side e M S := filter_congr h

private theorem vanishes {v : Fin 3 → ι} (sum : SumLaw B v) (h : votes v S)
    {x : ι → ZMod 2} (hx : x ∈ B) (zero : ∀ i ∈ S, x i = 0) :
    ∀ i, x (v i) = 0 := by
  have eq := sum x hx
  have all : x (v 0) = 0 ∧ x (v 1) = 0 ∧ x (v 2) = 0 := by
    rcases h with ⟨a,b⟩ | ⟨a,b⟩ | ⟨a,b⟩
    · exact ⟨zero _ a,zero _ b,by rw [eq,zero _ a,zero _ b,add_zero]⟩
    · rw [zero _ a,zero _ b,zero_add] at eq
      exact ⟨zero _ a,eq.symm,zero _ b⟩
    rw [zero _ a,zero _ b,add_zero] at eq
    exact ⟨eq.symm,zero _ a,zero _ b⟩
  intro i
  fin_cases i
  · exact all.1
  · exact all.2.1
  · exact all.2.2

theorem rank [Fintype ι] (sum : ∀ c ∈ M, SumLaw B (e c))
    (marked : ∀ c ∈ M, ∀ i, e c i ∈ T ↔ votes (e c) S)
    (rest : ∀ j, (¬ ∃ c ∈ M, ∃ i, e c i = j) → j ∈ T → j ∈ S) :
    finrank (ZMod 2) (project B T) ≤ finrank (ZMod 2) (project B S) := by
  let Z := fun D : Set ι ↦ B ⊓ LinearMap.ker (restrictCoords (ZMod 2) D)
  have sub : Z S ≤ Z T := by
    rintro x ⟨hx,hz⟩
    have zero (i) (hi : i ∈ S) : x i = 0 := congrFun (LinearMap.mem_ker.mp hz) ⟨i,hi⟩
    refine ⟨hx,LinearMap.mem_ker.mpr ?_⟩
    funext j
    change x j = 0
    by_cases h : ∃ c ∈ M, ∃ i, e c i = j.val
    · obtain ⟨c,hc,i,eq⟩ := h
      have mem : e c i ∈ T := eq.symm ▸ j.property
      rw [← eq]
      exact vanishes (sum c hc) ((marked c hc i).mp mem) hx zero i
    exact zero _ (rest j h j.property)
  have dim (D) : finrank (ZMod 2) (project B D) + finrank (ZMod 2) (Z D) =
      finrank (ZMod 2) B := finrank_map_add_finrank_inf_ker B (restrictCoords (ZMod 2) D)
  have := dim S
  have := dim T
  have := Submodule.finrank_mono sub
  omega

end Thinning

open Thinning

theorem round : Round := by
  intro ι C _ B e M S sep sum
  let T := {j | (∃ c ∈ M, (∃ i, e c i = j) ∧ votes (e c) S) ∨
    (¬ ∃ c ∈ M, ∃ i, e c i = j) ∧ j ∈ S}
  have marked (c) (hc : c ∈ M) (i) : e c i ∈ T ↔ votes (e c) S := by
    refine ⟨?_,fun h ↦ .inl ⟨c,hc,⟨i,rfl⟩,h⟩⟩
    rintro (⟨d,hd,⟨j,eq⟩,hv⟩|⟨hn,_⟩)
    · have he : d = c := by_contra fun h ↦ sep d hd c hc h j i eq
      exact he ▸ hv
    exact (hn ⟨c,hc,i,rfl⟩).elim
  have same (c) (hc : c ∈ M) := votes_iff (marked c hc)
  refine ⟨T,fun c hc i ↦ (marked c hc i).trans (same c hc).symm,side_eq same,?_⟩
  have left := Thinning.rank sum marked (by
    rintro j h (⟨c,hc,hi,_⟩|⟨_,hs⟩)
    · exact (h ⟨c,hc,hi⟩).elim
    exact hs)
  have other (c) (hc : c ∈ M) (i) : e c i ∈ Tᶜ ↔ votes (e c) Sᶜ := by
    rw [Set.mem_compl_iff,marked c hc,votes_compl]
  have right := Thinning.rank sum other (fun _ h ht hs ↦ ht (.inr ⟨h,hs⟩))
  exact Nat.sub_le_sub_right (Nat.add_le_add left right) _

end GroupOptimization.GeneralDeltaIP.Mark
