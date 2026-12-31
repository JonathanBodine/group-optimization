import GeneralDeltaIP.RouteFinish.Hall
import GeneralDeltaIP.SignedEars.Basic

/-! # Selecting a branch for each terminal and each extra index -/

namespace GroupOptimization.GeneralDeltaIP.Routing.Finish

open Signed Function
open scoped Classical

variable {I V : Type} {C : I → Set V} {G : Net V} {Z : Set V}
  {u v : V} {b : ZMod 2} {i : I}

/-- A nonterminal in a branch has no internal step. -/
theorem stationary (ready : Ready G C Z)
    (stop : ∀ x y a, G.adj x y a → ¬ Eligible C Z x y)
    (out : v ∉ Z) (p : Joined G (C i) v u) : v = u := by
  obtain ⟨_,_,sub,path⟩ := p
  obtain ⟨_,p⟩ := path.cost 0
  cases p with
  | nil => rfl
  | step adj _ tail =>
    apply False.elim
    apply stop _ _ _ (G.symm adj)
    refine ⟨out,?_⟩
    intro j k hj hk
    obtain ⟨hv,rest⟩ := Set.insert_subset_iff.mp sub
    have ji : j = i := by
      by_contra ne
      exact Set.disjoint_left.mp (ready.apart ne) hj (rest tail.left)
    have ki : k = i := by
      by_contra ne
      exact Set.disjoint_left.mp (ready.apart ne) hk hv
    exact ji.trans ki.symm

/-- Every matched neighbor belongs to a branch consisting of just that vertex. -/
theorem singleton (ready : Ready G C Z)
    (stop : ∀ x y a, G.adj x y a → ¬ Eligible C Z x y)
    (out : v ∉ Z) (edge : G.adj u v b) : ∃ i, C i = {v} := by
  have member : ∃ i, v ∈ C i := by
    by_contra miss
    exact stop _ _ _ edge ⟨out,fun _ j _ hv ↦ (miss ⟨j,hv⟩).elim⟩
  obtain ⟨j,hv⟩ := member
  rcases ready.branch j with conn|reach
  · refine ⟨j,Set.Subset.antisymm ?_ (Set.singleton_subset_iff.mpr hv)⟩
    intro x hx
    exact (stationary ready stop out (conn v hv x hx)).symm
  obtain ⟨z,hz,p⟩ := reach v hv
  exact False.elim (out ((stationary ready stop out p).symm ▸ hz))

/-- Assign distinct clean branches to terminals using Hall's condition,
then take extra branches missing the terminals and all matched neighbors. -/
theorem assign [Fintype I] [Fintype V] {t : ℕ} (ready : Ready G C Z)
    (size : 2*Z.ncard + t ≤ Fintype.card I)
    (stop : ∀ x y a, G.adj x y a → ¬ Eligible C Z x y) :
    ∃ f : (Z ⊕ Fin t) → I, Injective f ∧ (∀ j, Disjoint (C (f j)) Z) ∧
      ∀ z : Z, ∃ v ∈ C (f (.inl z)), ∃ b, G.adj z.val v b := by
  obtain ⟨p,inj,hit⟩ := neighbors ready (by omega)
  have each (z : Z) : ∃ i, C i = {p z.val} := by
    obtain ⟨out,_,edge⟩ := hit z z.property
    exact singleton ready stop out edge
  choose idx eq using each
  have le := (Set.ncard_union_le Z (p '' Z)).trans
    (Nat.add_le_add_left (Set.ncard_image_le (s := Z) (f := p)) _)
  obtain ⟨sp,away⟩ := spare ready.apart (Z ∪ p '' Z) t (by omega)
  have diff (z : Z) (j) : idx z ≠ sp j := by
    intro same
    have mem : p z.val ∈ C (sp j) := by rw [← same,eq]; exact Set.mem_singleton _
    exact Set.disjoint_left.mp (away j) mem (.inr (Set.mem_image_of_mem _ z.property))
  refine ⟨Sum.elim idx sp,?_,?_,?_⟩
  · rintro (x|x) (y|y) same
    · have e : idx x = idx y := same
      have h := congrArg C e
      rw [eq,eq,Set.singleton_eq_singleton_iff] at h
      exact congrArg Sum.inl (Subtype.ext (inj x.property y.property h))
    · exact (diff x y same).elim
    · exact (diff y x (Eq.symm same)).elim
    exact congrArg Sum.inr (sp.injective same)
  · rintro (z|j)
    · change Disjoint (C (idx z)) Z
      rw [eq]
      exact Set.disjoint_singleton_left.mpr (hit z z.property).1
    exact (away j).mono_right Set.subset_union_left
  intro z
  exact ⟨p z,show p z.val ∈ C (idx z) by rw [eq]; exact Set.mem_singleton _,
    (hit z z.property).2⟩

end GroupOptimization.GeneralDeltaIP.Routing.Finish
