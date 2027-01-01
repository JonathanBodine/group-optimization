import GeneralDeltaIP.Paper3.SpareCount

/-! # Matching the terminals that do not have singleton branches -/

set_option autoImplicit false

namespace GroupOptimization.GeneralDeltaIP.Paper.S3

open Signed Routing Terminal Function
open scoped Classical

variable {V I : Type} [Fintype V] [Fintype I] {G : Net V} {C : I → Set V}
  {Z : Set V} {t : ℕ}

theorem match_missing (ready : Ready G C Z)
    (stop : ∀ u v b, G.adj u v b → ¬ Eligible C Z u v)
    (size : 3 * Z.ncard / 2 + t ≤ Fintype.card I) :
    ∃ p : V → V, Set.InjOn p (missing C Z) ∧
      ∀ z ∈ missing C Z, p z ∉ Z ∧ ∃ b, G.adj z (p z) b := by
  let N (x : V) := {y | y ∉ Z ∧ ∃ b, G.adj x y b}
  apply matchAll (missing C Z) N
  intro X sub
  by_contra! short
  let A := Z ∪ hood N X
  have low := Set.ncard_le_ncard sub
  have incl : X ⊆ Z := fun _ h ↦ (sub h).1
  have cost := touch_count ready stop
  have hit := (Set.ncard_le_ncard (show {i | ¬Disjoint (C i) A} ⊆
      {i | ¬Disjoint (C i) Z} ∪ {i | ¬Disjoint (C i) (hood N X)} from by
        intro i hi
        by_cases hz : Disjoint (C i) Z
        · exact .inr (fun h ↦ hi (Disjoint.sup_right hz h))
        exact .inl hz)).trans (Set.ncard_union_le _ _)
  have small := touched C ready.apart (hood N X)
  have avoid : Misses C A := by
    by_contra none
    have eq : {i | ¬Disjoint (C i) A} = Set.univ :=
      Set.eq_univ_of_forall (fun i h ↦ none ⟨i,h⟩)
    rw [eq, Set.ncard_univ, Nat.card_eq_fintype_card] at hit
    omega
  have cut : Cut G A Xᶜ := by
    constructor
    · intro x
      by_cases hx : x ∈ X
      · exact .inl (.inl (incl hx))
      exact .inr hx
    intro x y b edge _ hx
    by_cases hy : y ∈ Z
    · exact .inl hy
    exact .inr ⟨x, not_not.mp hx, hy, b, edge⟩
  have h := ready.free A Xᶜ ⟨cut, Set.subset_union_left, avoid⟩
  have bound : A ∩ Xᶜ ⊆ (Z \ X) ∪ hood N X := by
    rintro x ⟨hx, out⟩
    exact hx.imp_left fun hz ↦ ⟨hz, out⟩
  have high := (Set.ncard_le_ncard bound).trans (Set.ncard_union_le _ _)
  have sum : (Z \ X).ncard + X.ncard = Z.ncard := by
    rw [← Set.ncard_union_eq Set.disjoint_sdiff_left, Set.sdiff_union_of_subset incl]
  omega

theorem stopped_spares (ready : Ready G C Z)
    (stop : ∀ u v b, G.adj u v b → ¬ Eligible C Z u v)
    (size : 3 * Z.ncard / 2 + t ≤ Fintype.card I) : WithSpares G Z t := by
  obtain ⟨p, inj, hit⟩ := match_missing ready stop size
  let Y := missing C Z
  let H := p '' Y
  obtain ⟨s, hs⟩ := reserve ready stop size H Set.ncard_image_le
  let R (z : Z) := {x : V | x = z.val ∨ z.val ∈ Y ∧ x = p z.val}
  have root (z : Z) : z.val ∈ R z := Or.inl rfl
  have inside (z : Z) : R z ⊆ Z ∪ H := by
    rintro x (rfl | ⟨hy, rfl⟩)
    · exact .inl z.property
    exact .inr ⟨_, hy, rfl⟩
  have apart : Pairwise fun i j ↦ Disjoint (R i) (R j) := by
    intro i j h
    apply Set.disjoint_left.mpr
    rintro x (hi | ⟨hi, he⟩) (hj | ⟨hj, hf⟩)
    · exact h (Subtype.ext (hi.symm.trans hj))
    · exact (hit _ hj).1 ((hi.symm.trans hf) ▸ i.property)
    · exact (hit _ hi).1 ((hj.symm.trans he) ▸ j.property)
    exact h (Subtype.ext (inj hi hj (he.symm.trans hf)))
  have touch (z : Z) : ∃ i, C i ⊆ R z := by
    by_cases h : z.val ∈ Y
    · obtain ⟨ho, _, he⟩ := hit _ h
      obtain ⟨i, hi⟩ := Finish.singleton ready stop ho he
      exact ⟨i, by rw [hi]; exact Set.singleton_subset_iff.mpr (.inr ⟨h,rfl⟩)⟩
    have hex : ∃ i, C i = {z.val} := by
      by_contra hn
      exact h ⟨z.property, fun i he ↦ hn ⟨i,he⟩⟩
    obtain ⟨i, hi⟩ := hex
    exact ⟨i, by rw [hi]; exact Set.singleton_subset_iff.mpr (root z)⟩
  let L := Sum.elim R (fun a ↦ C (s a))
  have sep : Pairwise (fun i j ↦ Disjoint (L i) (L j)) := by
    rintro (i | i) (j | j) ne
    · exact apart (fun h ↦ ne (congrArg Sum.inl h))
    · exact ((hs j).mono_right (inside i)).symm
    · exact (hs i).mono_right (inside j)
    exact ready.apart (s.injective.ne (fun h ↦ ne (congrArg Sum.inr h)))
  have clean (a) : Disjoint (C (s a)) Z := (hs a).mono_right Set.subset_union_left
  refine ⟨L, ?_, sep, ?_, ?_, root⟩
  · rintro (z | a)
    · exact ⟨_, root z⟩
    exact ready.active _
  · rintro (z | a)
    · have reach (x) (hx : x ∈ R z) : Joined G (R z) z.val x := by
        rcases hx with rfl | ⟨hy, rfl⟩
        · exact Signed.Joined.refl (root z)
        obtain ⟨_, he⟩ := (hit _ hy).2
        exact Joined.single he (root z) (.inr ⟨hy,rfl⟩)
      exact fun x hx y hy ↦ (reach x hx).symm.trans (reach y hy)
    rcases ready.branch (s a) with h | h
    · exact h
    obtain ⟨x,hx⟩ := ready.active (s a)
    obtain ⟨z,hz,path⟩ := h x hx
    exact (Set.disjoint_left.mp (clean a) path.right hz).elim
  intro a j ne
  have contains : ∃ i, C i ⊆ L j := by
    cases j with
    | inl z => exact touch z
    | inr b => exact ⟨s b, Set.Subset.rfl⟩
  obtain ⟨i, hi⟩ := contains
  have diff : s a ≠ i := by
    rintro rfl
    obtain ⟨x,hx⟩ := ready.active (s a)
    exact Set.disjoint_left.mp (sep ne) hx (hi hx)
  obtain ⟨b, x, hx, y, hy, e⟩ := ready.link _ (clean a) _ diff
  exact ⟨b, x, hx, y, hi hy, e⟩

end GroupOptimization.GeneralDeltaIP.Paper.S3
