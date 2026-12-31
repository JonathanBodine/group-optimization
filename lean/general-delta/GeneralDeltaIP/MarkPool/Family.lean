import GeneralDeltaIP.MarkPool.Basic

/-! # Maximal families charging three boundary vertices per mark -/

namespace GroupOptimization.GeneralDeltaIP.Mark.Selection

open Finset Thinning
open scoped Classical

variable {ι C V : Type} [Fintype C] {G : Ends ι V}
  {e : C → Fin 3 → ι} {a : C → Fin 3 → V} {cog : Bool} {s : ℕ} {Q : Finset C}

def Good (G : Ends ι V) (e : C → Fin 3 → ι) (Q : Finset C) : Prop :=
  ∀ S, Clean e univ S → minority e S → 3 * (Q ∩ marks e S).card ≤ width G S

theorem maximal (G : Ends ι V) (e : C → Fin 3 → ι) :
    ∃ Q, Good G e Q ∧ ∀ c ∉ Q, ¬ Good G e (insert c Q) := by
  let choices := univ.filter (Good G e)
  have ne : choices.Nonempty := by
    exact ⟨∅,mem_filter.mpr ⟨mem_univ _,fun _ _ _ ↦ by simp⟩⟩
  obtain ⟨Q,hQ,best⟩ := choices.exists_max_image card ne
  refine ⟨Q,(mem_filter.mp hQ).2,fun c hc g ↦ ?_⟩
  have bound := best (insert c Q) (mem_filter.mpr ⟨mem_univ _,g⟩)
  simp [hc] at bound

theorem violated (good : Good G e Q) {c : C} (fail : ¬ Good G e (insert c Q)) :
    ∃ S, Clean e univ S ∧ minority e S ∧ c ∈ marks e S ∧
      width G S ≤ 3 * (Q ∩ marks e S).card + 2 := by
  unfold Good at fail
  push Not at fail
  obtain ⟨S,clean,h,lt⟩ := fail
  have mem : c ∈ marks e S := by
    by_contra out
    rw [show insert c Q ∩ marks e S = Q ∩ marks e S by ext; simp; grind] at lt
    exact lt.not_ge (good S clean h)
  have sub : insert c Q ∩ marks e S ⊆ insert c (Q ∩ marks e S) := by
    intro x hx
    obtain ⟨p,q⟩ := mem_inter.mp hx
    exact mem_insert.mpr ((mem_insert.mp p).imp_right fun h ↦ mem_inter.mpr ⟨h,q⟩)
  have := (card_le_card sub).trans (card_insert_le ..)
  exact ⟨S,clean,h,mem,by omega⟩

variable [Fintype ι] [Fintype V]

theorem start (net : Network G cog e a) (Q : Finset C) :
    ∃ Y, Clean e univ Y ∧ marks e Y = Q ∧ width G Y ≤ 3 * Q.card := by
  induction Q using Finset.induction_on with
  | empty => exact ⟨∅,by simp [Clean,votes],by simp [marks,side,votes],by simp [empty]⟩
  | @insert c Q hc ih =>
    obtain ⟨Y,clean,eq,bound⟩ := ih
    obtain ⟨ok,single⟩ := mark_range net.separate c
    obtain ⟨whole,join⟩ := clean_union ok clean
    refine ⟨_,whole,join.trans ?_,?_⟩
    · change marks e (Set.range (e c)) ∪ marks e Y = _
      rw [single,eq,singleton_union]
    have := boundaryLaws G (Set.range (e c)) Y
    have := triple (net.form c)
    rw [card_insert_of_notMem hc]
    omega

theorem three (net : Network G cog e a) (good : Good G e Q) (many : s ≤ Q.card) :
    Pool G e s 3 ∅ Q (fun c ↦ Set.range (e c)) := by
  refine ⟨.inr rfl,by simp [Clean,votes],by simp [side,votes],by simp [empty],
    by simpa [empty] using many,?_,?_,?_,fun _ ↦ ⟨rfl,fun _ _ ↦ rfl⟩⟩
  · intro c hc
    obtain ⟨ok,single⟩ := mark_range net.separate c
    have small : minority e (Set.range (e c)) := by
      change 2 * (marks e _).card ≤ _
      rw [single,card_singleton]
      exact le_trans (by decide : 2 ≤ 6) net.many
    have lower := good _ ok small
    rw [single,inter_eq_right.mpr (singleton_subset_iff.mpr hc),card_singleton] at lower
    refine ⟨ok,single,by simp,?_⟩
    rw [Set.empty_union,empty,zero_add]
    exact le_antisymm (triple (net.form c)) lower
  · intro c hc d hd ne
    apply Set.disjoint_left.mpr
    rintro _ ⟨i,rfl⟩ ⟨j,eq⟩
    exact net.separate c (mem_univ _) d (mem_univ _) ne i j eq.symm
  intro S _ clean small j _ le
  rw [empty,zero_add]
  exact (Nat.mul_le_mul_left 3 le).trans (good _ clean small)

end GroupOptimization.GeneralDeltaIP.Mark.Selection
