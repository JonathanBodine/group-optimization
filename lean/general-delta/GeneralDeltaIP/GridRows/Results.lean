import GeneralDeltaIP.GridRows.Basic

/-! # Row types and their entries in the ordered basis -/

namespace GroupOptimization.GeneralDeltaIP.Grid

open Binary Relations Mark Block
open scoped Classical

variable {E : Type} [Fintype E] {U : Space E} {X Y : Set E} {P : Set (Set E)}
    {t : ℕ} {w v : E → Bits E} {r s e : E} {f : E → ℕ}

namespace Rows

/-- Two ordinary rows agreeing on the last terminal have identical
differences from their corresponding axes in the last basis. -/
theorem difference (b : BasisOrder U X Y P t f)
    (a : Axes U (X ∪ ordinary X Y P) w) (c : Axes U (Y ∪ ordinary X Y P) v)
    (hr : r ∈ ordinary X Y P) (hs : s ∈ ordinary X Y P)
    (agree : ∀ i ∈ Y, w r i = w s i) : w r - v r = w s - v s := by
  have wr := a r (.inr hr)
  have ws := a s (.inr hs)
  have vr := c r (.inr hr)
  have vs := c s (.inr hs)
  apply b.last.unique (U.sub_mem wr.1 vr.1) (U.sub_mem ws.1 vs.1)
  rintro i (iy|io)
  · have nr : i ≠ r := fun eq ↦ hr (.inl (.inr (eq ▸ iy)))
    have ns : i ≠ s := fun eq ↦ hs (.inl (.inr (eq ▸ iy)))
    rw [Pi.sub_apply,Pi.sub_apply,agree i iy,vr.2 i (.inl iy),vs.2 i (.inl iy),
      ite_eq_right nr,ite_eq_right ns]
  rw [Pi.sub_apply,Pi.sub_apply,wr.2 i (.inr io),ws.2 i (.inr io),
    vr.2 i (.inr io),vs.2 i (.inr io),sub_self,sub_self]

theorem entry (b : BasisOrder U X Y P t f)
    (a : Axes U (X ∪ ordinary X Y P) w) (c : Axes U (Y ∪ ordinary X Y P) v)
    (hr : r ∈ ordinary X Y P) (he : e ∈ ⋃₀ P) :
    w r e = if f r < f e then (w r - v r) e else 0 := by
  have outside : e ∉ X ∪ Y := fun h ↦ Set.disjoint_left.mp b.off h he
  have regular : r ∉ X ∪ Y := fun h ↦ hr (.inl h)
  have ne : f r ≠ f e := by
    intro same
    have eq := b.inj regular outside same
    exact hr (.inr (eq.symm ▸ he))
  rcases lt_or_gt_of_ne ne with lt | gt
  · have after : e ∈ (prefixSet X Y f (f e))ᶜ :=
      fun h ↦ h.elim (fun x ↦ outside (.inl x)) (fun z ↦ (lt_irrefl _) z.2)
    have before : r ∈ prefixSet X Y f (f e) := .inr ⟨regular,lt⟩
    have mem := (spanPrefix U X Y P t f b (f e)).2 after
    have zero := c.zero_of_hull (.inr hr) (Set.union_subset_union_right _ Set.sdiff_subset)
      (fun h ↦ h.elim (fun y ↦ regular (.inr y)) (fun z ↦ z.2 before)) mem
    rw [ite_eq_left lt,Pi.sub_apply,zero,sub_zero]
  have before : e ∈ prefixSet X Y f (f r) := .inr ⟨outside,gt⟩
  have after : r ∉ prefixSet X Y f (f r) :=
    fun h ↦ h.elim (fun x ↦ regular (.inl x)) (fun z ↦ (lt_irrefl _) z.2)
  rw [ite_eq_right gt.not_gt]
  exact a.zero_of_hull (.inr hr) (Set.union_subset_union_right _ Set.inter_subset_left)
    (fun h ↦ h.elim (fun x ↦ regular (.inl x)) (fun z ↦ after z.2))
    ((spanPrefix U X Y P t f b (f r)).1 before)

end Rows

theorem readRows : ReadRows := by
  intro E _ U X Y P t f b
  obtain ⟨w,a⟩ := b.first.axes
  obtain ⟨v,c⟩ := b.last.axes
  let code : (Y → ZMod 2) ≃ RowType t := Fintype.equivFinOfCardEq (by
    rw [Fintype.card_fun,ZMod.card,← Nat.card_eq_fintype_card,Nat.card_coe_set_eq,b.right])
  let z (r : E) := code (fun i ↦ w r i)
  let H (e : E) := {q | ∃ r ∈ ordinary X Y P, z r = q ∧ (w r - v r) e = 1}
  have tag (r s : E) : z r = z s ↔ ∀ i ∈ Y, w r i = w s i := by
    unfold z
    rw [code.injective.eq_iff]
    exact ⟨fun eq i hi ↦ congrFun eq ⟨i,hi⟩,fun same ↦ funext fun i ↦ same i i.property⟩
  refine ⟨w,z,H,b,a,fun r _ s _ ↦ tag r s,?_⟩
  intro r hr e he
  have mem : z r ∈ H e ↔ (w r - v r) e = 1 := by
    constructor
    · rintro ⟨s,hs,same,bit⟩
      rwa [Rows.difference b a c hr hs ((tag r s).mp same.symm)]
    exact fun bit ↦ ⟨r,hr,rfl,bit⟩
  rw [Rows.entry b a c hr he,mem]
  by_cases lt : f r < f e
  · simp only [lt,ite_true,true_and]
    exact (by decide : ∀ x : ZMod 2, x = if x = 1 then 1 else 0) _
  simp [lt]

end GroupOptimization.GeneralDeltaIP.Grid
