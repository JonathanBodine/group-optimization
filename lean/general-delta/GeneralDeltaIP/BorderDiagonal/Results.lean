import GeneralDeltaChallenges.BorderDiagonal

/-! # The independent border products of a diagonal subchart -/

namespace GroupOptimization.GeneralDeltaIP.Border

open Relations Function Module
open scoped Classical

private theorem nonzero_sum {I R C S T : Type} [Fintype I] [Nonempty I]
    {A : Chart R C S T} {p : I → R} {q : I → C} (good : valid A) (diag : independent A p q) :
    (∑ i, outer A (p i) (q i)) ≠ 0 := by
  intro zero
  have ip : Injective p := by
    intro i j eq
    by_contra ne
    have off := diag i j
    rw [ite_eq_right ne, eq, diag j j, ite_eq_left rfl] at off
    exact one_ne_zero off
  have iq : Injective q := by
    intro i j eq
    by_contra ne
    have off := diag i j
    rw [ite_eq_right ne, ← eq, diag i i, ite_eq_left rfl] at off
    exact one_ne_zero off
  have eval (x : Bits I) : evaluate (pick A p q).entry x = x := by
    funext j
    change (∑ i, x i * A.entry (p i) (q j)) = x j
    rw [Fintype.sum_eq_single j]
    · rw [diag, ite_eq_left rfl, mul_one]
    intro i ne
    rw [diag, ite_eq_right ne, mul_zero]
  refine good p q ip iq ⟨inferInstance, rfl, fun x h ↦ (eval x).symm.trans h, ?_⟩
  intro t
  refine ⟨fun j ↦ A.feed (q j) t, eval _, ?_⟩
  funext s
  have eq := congrFun zero (t, s)
  rw [Finset.sum_apply] at eq
  exact eq

theorem diagonal : Diagonal := by
  intro I R C S T _ A p q good diag
  refine Fintype.linearIndependent_iff.mpr fun c zero i ↦ ?_
  by_contra nz
  let D := support c
  have live : Nonempty ↥D := ⟨⟨i, nz⟩⟩
  have small : independent A (fun j : D ↦ p j.val) (fun j : D ↦ q j.val) := by
    intro j k
    by_cases eq : j = k
    · rw [diag, eq, ite_eq_left rfl, ite_eq_left rfl]
    rw [diag, ite_eq_right (mt Subtype.ext eq), ite_eq_right eq]
  apply nonzero_sum good small
  refine Eq.trans ?_ zero
  refine Fintype.sum_of_injective Subtype.val Subtype.val_injective _ _ ?_ ?_
  · intro j off
    have van : c j = 0 := by_contra fun ne ↦ off ⟨⟨j, ne⟩, rfl⟩
    rw [van, zero_smul]
  intro j
  have one := (by decide : ∀ a : ZMod 2, a ≠ 0 → a = 1) (c j.val) j.property
  rw [one, one_smul]

theorem blocks : Blocks := by
  intro I R C S T _ _ _ A M N good hit off
  choose p hp q hq one using hit
  have diag : independent A p q := by
    intro i j
    by_cases eq : i = j
    · rw [ite_eq_left eq, eq, one]
    rw [ite_eq_right eq]
    exact off i j eq _ (hp i) _ (hq j)
  have bound := (diagonal A p q good diag).fintype_card_le_finrank
  rwa [finrank_pi, Fintype.card_prod, mul_comm] at bound

theorem ferrers : Ferrers := by
  intro R C S T A d i j good out
  by_contra! bad
  obtain ⟨c, ⟨fc, ic⟩, missJ⟩ := Set.not_subset.mp bad.1
  obtain ⟨e, ⟨fe, je⟩, missI⟩ := Set.not_subset.mp bad.2
  have bit : ∀ a : ZMod 2, a ≠ 1 → a = 0 := by decide
  have jc : A.entry j c = 0 := bit _ (fun h ↦ missJ ⟨fc, h⟩)
  have ie : A.entry i e = 0 := bit _ (fun h ↦ missI ⟨fe, h⟩)
  let p (b : Bool) := if b then j else i
  let q (b : Bool) := if b then e else c
  have diag : independent A p q := by
    rintro (_ | _) (_ | _) <;> simp [p, q, ic, jc, ie, je]
  apply Bool.false_ne_true
  apply (diagonal A p q good diag).injective
  funext z
  change A.feed c z.1 * A.out i z.2 = A.feed e z.1 * A.out j z.2
  rw [fc, fe, out]

end GroupOptimization.GeneralDeltaIP.Border
