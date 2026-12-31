import GeneralDeltaChallenges.CliqueArms
import GeneralDeltaIP.SignedPaths.Results

/-! # Choosing contact roots and labels for the arms of a simple model -/

namespace GroupOptimization.GeneralDeltaIP.Clique

open Function Relations Signed
open scoped Classical

namespace ArmChoice

variable {M C : Type} {n : ℕ} {T : C → Set M} {R : C → M → ZMod 2 → Prop}
    {H : Net (M ⊕ C)} {p : Bits (M ⊕ C)} {B : Node n → Set (M ⊕ C)}

private theorem first {V : Type} {G : Net V} {S : Set V} {x y : V}
    (path : Joined G.clean S x y) (ne : x ≠ y) : ∃ z ∈ S, G.adj x z 0 := by
  obtain ⟨b,L,sub,h⟩ := path
  unfold Signed.Path at h
  generalize (0 : ℕ) = d at h
  cases h with
  | nil => exact (ne rfl).elim
  | step adj _ tail =>
    exact ⟨_,sub (Set.mem_insert_of_mem _ tail.left),adj.2 ▸ adj.1⟩

theorem neighbor (sub : H.Sub ((arms T R).shift p)) (model : SimpleExtra H B)
    {j : Node n} {i : C} (hi : Sum.inr i ∈ B j) :
    ∃ x ∈ T i, Sum.inl x ∈ B j ∧ H.adj (.inr i) (.inl x) 0 := by
  have other : ∃ v ∈ B j, Sum.inr i ≠ v := by
    obtain ⟨u,hu,v,hv,ne⟩ := model.room j
    by_cases same : Sum.inr i = u
    · exact ⟨v,hv,same.symm ▸ ne⟩
    exact ⟨u,hu,same⟩
  obtain ⟨v,hv,ne⟩ := other
  obtain ⟨x|t,hx,edge⟩ := first (model.tree j _ hi _ hv) ne
  · exact ⟨x,(sub edge).1,hx,edge⟩
  exact False.elim (sub edge)

theorem root [Nonempty M] (sub : H.Sub ((arms T R).shift p)) (model : SimpleExtra H B)
    (i : C) : ∃ x, ((T i).Nonempty → x ∈ T i) ∧
      ∀ j, Sum.inr i ∈ B j → Sum.inl x ∈ B j ∧ H.adj (.inr i) (.inl x) 0 := by
  by_cases used : ∃ j, Sum.inr i ∈ B j
  · obtain ⟨j,hj⟩ := used
    obtain ⟨x,hx,mem,edge⟩ := neighbor sub model hj
    refine ⟨x,fun _ ↦ hx,fun l hl ↦ ⟨?_,edge⟩⟩
    have eq : j = l := by_contra fun ne ↦ Set.disjoint_left.mp (model.apart ne) hj hl
    exact eq ▸ mem
  have possible : ∃ x, (T i).Nonempty → x ∈ T i := by
    by_cases h : (T i).Nonempty
    · obtain ⟨x,hx⟩ := h
      exact ⟨x,fun _ ↦ hx⟩
    exact ⟨Classical.arbitrary M,fun non ↦ (h non).elim⟩
  obtain ⟨x,hx⟩ := possible
  exact ⟨x,hx,fun j hj ↦ (used ⟨j,hj⟩).elim⟩

theorem label (possible : ∀ i, ∀ x ∈ T i, ∃ a, R i x a)
    (sub : H.Sub ((arms T R).shift p)) (model : SimpleExtra H B)
    (i : C) (x : M) : ∃ b, (x ∈ T i → R i x b) ∧
      ∀ a, H.adj (.inr i) (.inl x) a → b = p (.inr i) + a + p (.inl x) := by
  by_cases used : ∃ a, H.adj (.inr i) (.inl x) a
  · obtain ⟨a,ha⟩ := used
    exact ⟨_,fun _ ↦ (sub ha).2,fun c hc ↦ by rw [model.unique ha hc]⟩
  have free : ∃ b, x ∈ T i → R i x b := by
    by_cases mem : x ∈ T i
    · obtain ⟨b,hb⟩ := possible i x mem
      exact ⟨b,fun _ ↦ hb⟩
    exact ⟨0,fun hx ↦ (mem hx).elim⟩
  obtain ⟨b,hb⟩ := free
  exact ⟨b,hb,fun a ha ↦ (used ⟨a,ha⟩).elim⟩

end ArmChoice

theorem chooseArms : ChooseArms := by
  intro M C _ n T R possible p H B sub model
  choose r roots internal using ArmChoice.root sub model
  choose w allowed edge using ArmChoice.label possible sub model
  refine ⟨w,r,allowed,roots,?_,fun j i ↦ internal i j,?_⟩
  · intro j
    obtain ⟨x|i,h⟩ := model.active j
    · exact ⟨x,h⟩
    exact ⟨r i,(internal i j h).1⟩
  rintro (x|i) (y|j) a adj
  · exact False.elim (sub adj)
  · exact ⟨x,j,.inl ⟨rfl,rfl⟩,(sub adj).1,edge j x a (H.symm adj)⟩
  · exact ⟨y,i,.inr ⟨rfl,rfl⟩,(sub adj).1,edge i y a adj⟩
  exact False.elim (sub adj)

end GroupOptimization.GeneralDeltaIP.Clique
