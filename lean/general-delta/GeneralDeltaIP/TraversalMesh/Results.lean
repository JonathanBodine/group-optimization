import GeneralDeltaChallenges.TraversalMesh

/-! # Comparing the two potential summands on clean levels of a mesh -/

namespace GroupOptimization.GeneralDeltaIP.Traversal

open Relations
open scoped Classical

theorem cleanTwo : CleanTwo := by
  intro V _ L D apart large
  let bad := {A ∈ L | ¬ Disjoint A D}
  let good := {A ∈ L | Disjoint A D}
  have hit (A : bad) : ∃ x : D, x.val ∈ A.val := by
    obtain ⟨x, hx, hd⟩ := Set.not_disjoint_iff.mp A.property.2
    exact ⟨⟨x, hd⟩, hx⟩
  choose f mem using hit
  have inj : Function.Injective f := by
    intro A B same
    apply Subtype.ext
    by_contra ne
    exact Set.disjoint_left.mp (apart A.property.1 B.property.1 ne) (mem A) (same.symm ▸ mem B)
  have few : bad.ncard ≤ D.ncard := by
    simpa only [Fintype.card_eq_nat_card, Nat.card_coe_set_eq] using Fintype.card_le_of_injective f inj
  have cover : L ⊆ bad ∪ good := by
    intro A ha
    by_cases h : Disjoint A D
    · exact .inr ⟨ha, h⟩
    exact .inl ⟨ha, h⟩
  have bound := (Set.ncard_le_ncard cover).trans (Set.ncard_union_le bad good)
  by_contra none
  have small : good.ncard ≤ 1 := by
    apply Set.ncard_le_one_iff_subsingleton.mpr
    intro A ha B hb
    by_contra ne
    exact none ⟨A, ha.1, B, hb.1, ha.2, hb.2, ne⟩
  omega

theorem compareOn : CompareOn := by
  intro E V a b X Y A cover tied x hx y hy h hh g hg eq
  have agree (u) (hu : u ∈ A) : x u + h u = y u + g u :=
    (by decide : ∀ x y h g : ZMod 2, x + y = h + g → x + h = y + g) _ _ _ _ (eq u hu)
  apply tied (fun u ↦ x u + h u)
  rintro u hu v hv ⟨e, _, join⟩
  have hit : e ∈ X ∪ Y := cover.symm ▸ Set.mem_univ e
  rcases hit with he | he
  · rcases join with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rw [hx e he, hh e he]
  rw [agree u hu, agree v hv]
  rcases join with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rw [hy e he, hg e he]

theorem opposite : Opposite := by
  rintro E V _ a b L X Y D apart tied cover solve many ⟨u, left⟩ ⟨v, right⟩
  obtain ⟨A, ha, B, hb, ad, bd, ne⟩ := cleanTwo L D apart many
  let z : Bits V := A.indicator 1
  obtain ⟨x, hx, y, hy, eq⟩ := solve z
  have value (C) (hc : C ∈ L) (cd : Disjoint C D) (c : ZMod 2)
      (fixed : ∀ w ∈ C, z w = c) : x u + y v = c := by
    obtain ⟨i, hi, ui⟩ := left C hc cd
    obtain ⟨j, hj, vj⟩ := right C hc cd
    have sum (w) (hw : w ∈ C) : x w + y w = c :=
      (eq w (Set.disjoint_left.mp cd hw)).trans (fixed w hw)
    have same := compareOn a b X Y C cover (tied C hc) x hx y hy 0
      (fun _ _ ↦ rfl) (fun _ ↦ c) (fun _ _ ↦ rfl)
      (fun w hw ↦ (sum w hw).trans (zero_add c).symm) i hi j hj
    have xi : x i = x j := by simpa using same
    rw [ui x hx, vj y hy, xi, sum j hj]
  have one := value A ha ad 1 (fun w hw ↦ Set.indicator_of_mem hw _)
  have zero := value B hb bd 0 (fun w hw ↦
    Set.indicator_of_notMem (Set.disjoint_right.mp (apart ha hb ne) hw) _)
  exact one_ne_zero (one.symm.trans zero)

end GroupOptimization.GeneralDeltaIP.Traversal
