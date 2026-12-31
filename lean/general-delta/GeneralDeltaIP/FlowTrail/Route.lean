import GeneralDeltaChallenges.FlowTrail
import GeneralDeltaIP.FlowEquality.Words

/-! # Finding a signed trail by following an outstanding deficit -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Flow.Trail

open Finset Matrix
open scoped Classical

open GainGraphs

variable {V I G : Type} {f : I → Dart V} {γ : I → G} {S T : Finset I}
  {x y : State V}

theorem direction (d : Dart V) (x : State V) (h : 0 < sgn x.2 * d.val x.1) :
    d.tail = x ∨ mate d.head = x := by
  obtain ⟨⟨u,a⟩,⟨v,b⟩,ne⟩ := d
  obtain ⟨w,c⟩ := x
  by_cases l : w = u <;> by_cases r : w = v <;> cases c <;> cases a <;> cases b <;>
    simp [Dart.val,atom,sgn,l,r,mate] at h ⊢ <;> grind

theorem leave (f : I → Dart V) (γ : I → G) (x y : State V)
    (ne : x ≠ y) (eq : (∑ i ∈ S, Values f i) = atom x - atom y) :
    ∃ e : I × Bool, e.1 ∈ S ∧ (gainLift f γ).tail e = x := by
  have pos : 0 < ∑ i ∈ S, sgn x.2 * Values f i x.1 := by
    rw [← mul_sum,← Finset.sum_apply,eq]
    obtain ⟨u,a⟩ := x
    obtain ⟨v,b⟩ := y
    by_cases e : u = v <;> cases a <;> cases b <;> simp [atom,sgn,e] at ne ⊢
  obtain ⟨i,hi,h⟩ : ∃ i ∈ S, 0 < sgn x.2 * Values f i x.1 := by
    by_contra! hn
    exact pos.not_ge (sum_nonpos hn)
  rcases direction (f i) x h with t|t
  · exact ⟨(i,true),hi,t⟩
  exact ⟨(i,false),hi,t⟩

theorem route (f : I → Dart V) (γ : I → G) (S : Finset I) (x y : State V)
    (eq : (∑ i ∈ S, Values f i) = atom x - atom y) :
    ∃ L, Follows (gainLift f γ) x L y ∧ (L.map Prod.fst).Nodup ∧
      ∀ e ∈ L, e.1 ∈ S := by
  by_cases h : x = y
  · exact ⟨[],h,by simp,by simp⟩
  obtain ⟨e,a,b⟩ := leave f γ x y h eq
  subst x
  have rest : ∑ i ∈ S.erase e.1, Values f i = atom ((gainLift f γ).head e) - atom y := by
    rw [← add_sum_erase _ _ a,show Values f e.1 = _ from (Equality.reading f γ e).value] at eq
    rw [eq_sub_of_add_eq' eq]
    abel
  obtain ⟨L,w,nd,sub⟩ := route f γ _ _ y rest
  refine ⟨e::L,⟨rfl,w⟩,List.nodup_cons.mpr ⟨?_,nd⟩,?_⟩
  · intro bad
    obtain ⟨j,hj,he⟩ := List.mem_map.mp bad
    exact (mem_erase.mp (sub j hj)).1 he
  intro j hj
  rcases List.mem_cons.mp hj with rfl|m
  · exact a
  exact (mem_erase.mp (sub j m)).2
termination_by S.card
decreasing_by exact card_erase_lt_of_mem a

end GroupOptimization.GeneralDeltaIP.Flow.Trail
