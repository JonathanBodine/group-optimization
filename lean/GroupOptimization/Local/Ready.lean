module

public import GroupOptimization.Local.Domain

/-!
# Independent extensions in a finite ring family

The immediate covers of Y are exactly the ways of adjoining one minimal missing
class in Appendix C. We use sets themselves as indices, avoiding quotient elements.
Distinct covers intersect in Y. A union of them admits complementary extensions
for the backwards uncrossing in the proof of the terminal-set claim.
-/

@[expose] public section

noncomputable section

namespace GroupOptimization.Positive.Local

open Finset
open scoped Classical

variable {V : Type*} [DecidableEq V] {D B : Finset (Finset V)}
variable {Y X A T : Finset V} {F : Finset V → ℝ} {η : ℝ}

/-- Immediate strict supersets of Y in the family. -/
def ready (D : Finset (Finset V)) (Y : Finset V) : Finset (Finset V) :=
  D.filter fun X ↦ Y ⊂ X ∧ ∀ Z ∈ D, Y ⊂ Z → Z ⊆ X → Z = X

theorem mem_ready : X ∈ ready D Y ↔ X ∈ D ∧ Y ⊂ X ∧ ∀ Z ∈ D, Y ⊂ Z → Z ⊆ X → Z = X :=
  mem_filter

theorem ready_between (hx : X ∈ D) (hyx : Y ⊂ X) :
    ∃ A ∈ ready D Y, A ⊆ X := by
  let C := D.filter fun U ↦ Y ⊂ U ∧ U ⊆ X
  obtain ⟨A, ha, hmin⟩ := C.exists_min_image card
    ⟨X, mem_filter.mpr ⟨hx, hyx, Subset.rfl⟩⟩
  obtain ⟨hd, hy, hs⟩ := mem_filter.mp ha
  exact ⟨A, mem_ready.mpr ⟨hd, hy, fun Z hz hyz hza ↦
    eq_of_subset_of_card_le hza (hmin Z (mem_filter.mpr ⟨hz, hyz, hza.trans hs⟩))⟩, hs⟩

/-- A member containing one new element of an immediate extension contains
the entire new part of that extension. -/
theorem ready_forced (hD : UnionInterClosed D) (ha : A ∈ ready D Y) (hx : X ∈ D)
    (hy : Y ∈ D) {v : V} (hva : v ∈ A) (hvx : v ∈ X) (hvy : v ∉ Y) :
    A ⊆ Y ∪ X := by
  obtain ⟨had, hya, hmin⟩ := mem_ready.mp ha
  have hs : Y ⊂ A ∩ (Y ∪ X) := by
    refine ⟨subset_inter hya.1 subset_union_left, fun h ↦ ?_⟩
    exact hvy (h (mem_inter.mpr ⟨hva, mem_union_right _ hvx⟩))
  exact inter_eq_left.mp (hmin _ (hD.inter had (hD.union hy hx)) hs inter_subset_left)

theorem ready_inter (hD : UnionInterClosed D) (ha : A ∈ ready D Y) (hx : X ∈ ready D Y)
    (hne : A ≠ X) : A ∩ X = Y := by
  obtain ⟨had, hya, hma⟩ := mem_ready.mp ha
  obtain ⟨hxd, hyx, hmx⟩ := mem_ready.mp hx
  have hsub : Y ⊆ A ∩ X := subset_inter hya.1 hyx.1
  refine (eq_of_subset_of_card_le hsub ?_).symm
  by_contra! hlt
  have hs : Y ⊂ A ∩ X := ⟨hsub, fun h ↦ hlt.not_ge (card_le_card h)⟩
  have hd := hD.inter had hxd
  exact hne ((hma _ hd hs inter_subset_left).symm.trans (hmx _ hd hs inter_subset_right))

/-- Simultaneously add a set of independent extensions. -/
def full (Y : Finset V) (B : Finset (Finset V)) : Finset V := Y ∪ cover B

@[simp] theorem mem_full {v : V} : v ∈ full Y B ↔ v ∈ Y ∨ ∃ A ∈ B, v ∈ A := by
  simp [full]

@[simp] theorem full_empty : full Y ∅ = Y := by ext; simp

theorem full_insert : full Y (insert X B) = X ∪ full Y B := by
  ext
  simp [or_left_comm]

theorem subset_full (Y : Finset V) (B : Finset (Finset V)) : Y ⊆ full Y B := subset_union_left

theorem full_mono {C : Finset (Finset V)} (h : B ⊆ C) : full Y B ⊆ full Y C := by
  intro v hv
  rcases mem_full.mp hv with hy | ⟨A, ha, hva⟩
  · exact subset_full _ _ hy
  exact mem_full.mpr (.inr ⟨A, h ha, hva⟩)

theorem full_mem (hD : UnionInterClosed D) (hy : Y ∈ D) (hb : B ⊆ ready D Y) : full Y B ∈ D := by
  induction B using Finset.induction_on with
  | empty => simpa using hy
  | @insert A B _ ih =>
    obtain ⟨ha, hb'⟩ := insert_subset_iff.mp hb
    rw [full_insert]
    exact hD.union (mem_ready.mp ha).1 (ih hb')

theorem strict_full (hb : B ⊆ ready D Y) (hn : B.Nonempty) : Y ⊂ full Y B := by
  obtain ⟨A, ha⟩ := hn
  exact ⟨subset_full .., fun h ↦ (mem_ready.mp (hb ha)).2.1.2
    ((subset_cover ha).trans (subset_union_right.trans h))⟩

/-- Each successive addition gives exactly the original set at the meet. -/
theorem ready_inter_full (hD : UnionInterClosed D) (hb : B ⊆ ready D Y)
    (ha : A ∈ ready D Y) (hn : A ∉ B) : A ∩ full Y B = Y := by
  refine Subset.antisymm ?_ (subset_inter (mem_ready.mp ha).2.1.1 (subset_full ..))
  intro v hv
  obtain ⟨hva, hf⟩ := mem_inter.mp hv
  rcases mem_full.mp hf with hy | ⟨X, hx, hvx⟩
  · exact hy
  have hne : A ≠ X := fun h ↦ hn (h ▸ hx)
  exact (ready_inter hD ha (hb hx) hne) ▸ mem_inter.mpr ⟨hva, hvx⟩

/-- A complementary set exists for every member below the combined extension. -/
theorem full_complement (hD : UnionInterClosed D) (hy : Y ∈ D) (hb : B ⊆ ready D Y)
    (hx : X ∈ D) (hs : X ⊆ full Y B) :
    ∃ Z ∈ D, X ∩ Z = X ∩ Y ∧ X ∪ Z = full Y B := by
  let C := B.filter fun A ↦ ¬ A ⊆ Y ∪ X
  have hc : C ⊆ B := filter_subset _ _
  refine ⟨full Y C, full_mem hD hy (hc.trans hb), ?_, ?_⟩
  · refine Subset.antisymm ?_ (inter_subset_inter Subset.rfl (subset_full ..))
    intro v hv
    obtain ⟨hvx, hf⟩ := mem_inter.mp hv
    refine mem_inter.mpr ⟨hvx, ?_⟩
    rcases mem_full.mp hf with hvy | ⟨A, ha, hva⟩
    · exact hvy
    by_contra hvy
    exact (mem_filter.mp ha).2 (ready_forced hD (hb (hc ha)) hx hy hva hvx hvy)
  refine Subset.antisymm (union_subset hs (full_mono hc)) ?_
  intro v hv
  rcases mem_full.mp hv with hvy | ⟨A, ha, hva⟩
  · exact mem_union_right _ (subset_full _ _ hvy)
  by_cases hin : A ⊆ Y ∪ X
  · rcases mem_union.mp (hin hva) with hvy | hvx
    · exact mem_union_right _ (subset_full _ _ hvy)
    exact mem_union_left _ hvx
  exact mem_union_right _ (mem_full.mpr (.inr ⟨A, mem_filter.mpr ⟨ha, hin⟩, hva⟩))

/-- Choosing one representative of each new class makes Y the largest
remaining member. -/
theorem ready_representatives (hD : UnionInterClosed D) (hy : Y ∈ D) :
    ∃ P : Finset V, P.card ≤ (ready D Y).card ∧ Disjoint Y P ∧
      ∀ ⦃X⦄, X ∈ D → Disjoint X P → X ⊆ Y := by
  have hex (A : ↥(ready D Y)) : ∃ v ∈ A.val, v ∉ Y :=
    exists_of_ssubset (mem_ready.mp A.property).2.1
  choose r hr hmiss using hex
  let P := (ready D Y).attach.image r
  refine ⟨P, card_image_le.trans card_attach.le, ?_, ?_⟩
  · apply disjoint_right.mpr
    intro v hp
    obtain ⟨A, _, rfl⟩ := mem_image.mp hp
    exact hmiss A
  intro X hx hd
  by_contra hn
  have hs : Y ⊂ Y ∪ X := ⟨subset_union_left, fun h ↦ hn (subset_union_right.trans h)⟩
  obtain ⟨A, ha, hsub⟩ := ready_between (hD.union hy hx) hs
  let U : ↥(ready D Y) := ⟨A, ha⟩
  have hp : r U ∈ P := mem_image_of_mem r (mem_attach _ U)
  exact (mem_union.mp (hsub (hr U))).elim (hmiss U) (fun hv ↦ disjoint_left.mp hd hv hp)

/-- Deleting specified representatives blocks at most one immediate cover per point. -/
theorem ready_avoid (hD : UnionInterClosed D) {P : Finset V} (hd : Disjoint Y P) :
    (ready D Y).card ≤ (avoid (ready D Y) P).card + P.card := by
  let B := ready D Y \ avoid (ready D Y) P
  have hex (A : ↥B) : ∃ v : ↥P, v.val ∈ A.val := by
    obtain ⟨ha, hbad⟩ := mem_sdiff.mp A.property
    obtain ⟨v, hva, hvp⟩ := not_disjoint_iff.mp
      (show ¬ Disjoint A.val P from fun h ↦ hbad (mem_avoid.mpr ⟨ha, h⟩))
    exact ⟨⟨v, hvp⟩, hva⟩
  choose r hr using hex
  have hinj : Function.Injective r := by
    intro A C he
    apply Subtype.ext
    by_contra hne
    have hi := ready_inter hD (mem_sdiff.mp A.property).1 (mem_sdiff.mp C.property).1 hne
    have hv : (r A).val ∈ Y := by
      rw [← hi]
      exact mem_inter.mpr ⟨hr A, he.symm ▸ hr C⟩
    exact disjoint_left.mp hd hv (r A).property
  have hcard : B.card ≤ P.card := card_le_card_of_injective hinj
  unfold B at hcard
  rw [card_sdiff_of_subset (show avoid (ready D Y) P ⊆ ready D Y from filter_subset _ _)] at hcard
  omega

/-- Terminal reward estimate in terms of the number of available extensions. -/
theorem Rich.ready_cost (hD : Rich D F T η) (hF : RewardSupermodular D F) (hy : Y ∈ D)
    (hη : 0 ≤ η) : F T - (ready D Y).card * η ≤ F Y := by
  obtain ⟨P, hp, hd, hmax⟩ := ready_representatives hD.ring hy
  obtain ⟨U, hu, hud, humax, hbound⟩ := hD.exclude_many hF P
  have he : U = Y := Subset.antisymm (hmax hu hud) (humax hy hd)
  rw [he] at hbound
  exact le_trans (sub_le_sub_left (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hp) hη) _) hbound

end GroupOptimization.Positive.Local
