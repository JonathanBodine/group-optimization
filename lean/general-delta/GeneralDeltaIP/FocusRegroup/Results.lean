import GeneralDeltaChallenges.FocusWire
import GeneralDeltaIP.FocusContacts.Results
import GeneralDeltaIP.MarkBond.Results

/-! # Grouping cographic readings by the centers of their stars -/

namespace GroupOptimization.GeneralDeltaIP.Focus

open Binary Block Function
open scoped Classical

namespace Regrouping

variable {M V : Type} {G : Mark.Ends M V} {H : Set V} {i : M} {v : V}

theorem left : i ∈ packet G H (.inl v) ↔ v ∈ H ∧ Mark.Incident G i v := by
  by_cases t : G.tail i ∈ H <;> by_cases h : G.head i ∈ H <;>
    simp [packet,first,last,owner,t,h,Mark.Incident] <;> grind

theorem right {j : M} :
    i ∈ packet G H (.inr j) ↔ i = j ∧ G.tail i ∉ H ∧ G.head i ∉ H := by
  by_cases t : G.tail i ∈ H <;> by_cases h : G.head i ∈ H <;>
    simp [packet,first,last,owner,t,h]

theorem incident {e : Fin 3 → M} {a : Fin 3 → V} (star : Mark.IsStar G e v a) :
    Set.range e = {i | Mark.Incident G i v} := by
  apply Set.Subset.antisymm _ (fun i hi ↦ star.2.2.2 i hi)
  rintro _ ⟨j,rfl⟩
  rcases star.2.2.1 j with hit | hit
  · exact Or.inl hit.1
  exact Or.inr hit.2

theorem size [Fintype M] (stars : Stars G H) (j : V ⊕ M) :
    (packet G H j).ncard ≤ 3 := by
  cases j with
  | inl v =>
    by_cases hv : v ∈ H
    · obtain ⟨e,a,inj,star⟩ := stars v hv
      have sub : packet G H (.inl v) ⊆ Set.range e := fun i hi ↦
        star.2.2.2 i (left.mp hi).2
      apply (Set.ncard_le_ncard sub).trans
      rw [Set.ncard_range_of_injective inj,Nat.card_fin]
    have empty : packet G H (.inl v) = ∅ := Set.eq_empty_of_forall_notMem
      fun i hi ↦ hv (left.mp hi).1
    simp [empty]
  | inr j =>
    have sub : packet G H (.inr j) ⊆ {j} := fun _ hi ↦ (right.mp hi).1
    apply (Set.ncard_le_ncard sub).trans
    rw [Set.ncard_singleton]
    decide

theorem choose [Fintype M] [Fintype V] (large : 11 ≤ Fintype.card M)
    (four : InternalFour (dual (Mark.tension G))) {S : Set M}
    (shape : Device.Shape (dual (Mark.tension G)) S) :
    ∃ b : V ⊕ M,
      (∀ v, b = .inl v → (∃ e a, Injective e ∧ Mark.IsStar G e v a) ∧
        S = {i | Mark.Incident G i v}) ∧
      (∀ i, b = .inr i → S ⊆ {i}) := by
  rcases shape with sub | ⟨e,inj,rfl,par⟩
  · obtain ⟨i,hi⟩ : ∃ i : M, S ⊆ {i} := by
      by_cases h : S.Nonempty
      · obtain ⟨i,hi⟩ := h
        exact ⟨i,fun _ hj ↦ sub hj hi⟩
      obtain ⟨i⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card M by omega)
      exact ⟨i,fun j hj ↦ (h ⟨j,hj⟩).elim⟩
    exact ⟨.inr i,by simp,by simpa using hi⟩
  have primal : InternalFour (Mark.tension G) := by
    simpa only [InternalFour,cutOrder_dual] using four
  obtain ⟨v,a,star⟩ := Mark.star G e primal large (triangleTest _ e four inj par)
  refine ⟨.inl v,?_,by simp⟩
  intro w hw
  obtain rfl := Sum.inl.inj hw
  exact ⟨⟨e,a,inj,star⟩,incident star⟩

end Regrouping

theorem regroup : Regroup := by
  intro M V C _ _ _ G q cover shape large four
  choose b center edge using fun c ↦ Regrouping.choose large four (shape c)
  let H : Set V := {v | ∃ c, b c = .inl v}
  let d : C → V ⊕ M := Sum.elim Sum.inl (first G H) ∘ b
  have stars : Stars G H := by
    rintro v ⟨c,hc⟩
    exact (center c v hc).1
  refine ⟨H,d,stars,?_,Regrouping.size stars⟩
  intro j
  ext i
  constructor
  · rintro ⟨c,hc,hi⟩
    change d c = j at hc
    subst j
    unfold d
    rw [comp_apply]
    cases eq : b c with
    | inl v =>
      rw [(center c v eq).2] at hi
      exact Regrouping.left.mpr ⟨⟨c,eq⟩,hi⟩
    | inr k =>
      have same : i = k := edge c k eq hi
      subst k
      exact Or.inl rfl
  intro mem
  cases j with
  | inl v =>
    obtain ⟨⟨c,hc⟩,hit⟩ := Regrouping.left.mp mem
    refine ⟨c,show d c = .inl v by simp [d,hc],?_⟩
    rw [(center c v hc).2]
    exact hit
  | inr k =>
    obtain ⟨rfl,tail,head⟩ := Regrouping.right.mp mem
    obtain ⟨c,hc⟩ := cover i
    refine ⟨c,?_,hc⟩
    change d c = .inr i
    cases eq : b c with
    | inl v =>
      have hv : v ∈ H := ⟨c,eq⟩
      rw [(center c v eq).2] at hc
      rcases hc with h | h
      · exact (tail (h.symm ▸ hv)).elim
      exact (head (h.symm ▸ hv)).elim
    | inr j =>
      have same : i = j := edge c j eq hc
      subst j
      simp [d,eq,first,owner,tail,head]

end GroupOptimization.GeneralDeltaIP.Focus
