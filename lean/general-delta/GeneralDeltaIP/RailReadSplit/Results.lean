import GeneralDeltaChallenges.RailReadCombined
import GeneralDeltaIP.RailOrientSecond.Basic

/-! # Separation of the two grouped rail readings -/

namespace GroupOptimization.GeneralDeltaIP.RailRead

open Function Relations SquareTest Records Rails RailPlan RailOrder

private theorem groupedInj {J M : Type} {p : ℕ} {r : Fin (p*4) → M → J}
    (h : Injective (uncurry r)) : Injective (grouped r) := by
  rintro ⟨i,a,b⟩ ⟨j,c,d⟩ eq
  have e : (item i a,b) = (item j c,d) := h eq
  obtain ⟨row,rfl⟩ := Prod.mk.inj e
  have same : (i,a) = (j,c) := finProdFinEquiv.injective row
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj same
  rfl

theorem poolInj : PoolInj := by
  intro J n h p P q rev
  have right : Injective (uncurry (single (sampleRow q rev))) := by
    rintro ⟨i,⟨⟩⟩ ⟨j,⟨⟩⟩ eq
    have same : i = j := (transformInvol rev).injective (q.rows eq)
    rw [same]
  rintro (i|i) (j|j) eq
  · exact congrArg Sum.inl (groupedInj q.first.rows eq)
  · exact (q.outside (item i.1 i.2.1) (transform rev (item j.1 j.2.1)) i.2.2 eq).elim
  · exact (q.outside (item j.1 j.2.1) (transform rev (item i.1 i.2.1)) j.2.2 eq.symm).elim
  · exact congrArg Sum.inr (groupedInj right eq)

theorem separateOf (fold : Fold) : Separate := by
  intro J n h p P Q q rev center
  constructor
  · intro x i a
    rw [← fold center.first (leftHalf x) i a]
    unfold SquareTest.transpose
    rw [Fintype.sum_sum_type]
    have hzero : ∑ t : Bundle p Unit, x (.inr t) *
        (Q ∘ pool q rev) (.inr t) (group q.first.col i a) = 0 := by
      apply Finset.sum_eq_zero
      intro t _
      have z := center.horizontal (transform rev (item t.1 t.2.1)) (item i a.1) a.2
      exact (congrArg (x (.inr t) * ·) z).trans (mul_zero _)
    rw [hzero,add_zero]
    rfl
  · intro x i a
    rw [← fold center.second (rightHalf x) i a]
    unfold SquareTest.transpose
    rw [Fintype.sum_sum_type]
    have hzero : ∑ t : Bundle p Bool, x (.inl t) *
        (Q ∘ pool q rev) (.inl t) (group (sampleCol q rev) i a) = 0 := by
      apply Finset.sum_eq_zero
      intro t _
      have z := center.vertical (item t.1 t.2.1) (transform rev (item i a.1)) t.2.2 a.2
      exact (congrArg (x (.inl t) * ·) z).trans (mul_zero _)
    rw [hzero,zero_add]
    rfl

theorem constraint : Constraint := by
  intro p n k l Q v w U D L split u s x
  have tieL (i : Laces p k) (b : Bool) :
      SquareTest.transpose Q x (tiesAt v w u s (.inl i) b) =
      weight Laminar.triple U (leftHalf x) i.1 (if b then u.stop i.2 else u.start i.2) :=
    split.first x i.1 _
  have tieR (i : Laces p l) (b : Bool) :
      SquareTest.transpose Q x (tiesAt v w u s (.inr i) b) =
      weight D L (rightHalf x) i.1 (if b then s.stop i.2 else s.start i.2) :=
    split.second x i.1 _
  constructor
  · rintro ⟨off,ties⟩
    refine ⟨⟨fun i h ↦ off (.inl i) h,?_⟩,⟨fun i h ↦ off (.inr i) h,?_⟩⟩
    · exact fun i ↦ (tieL i false).symm.trans ((ties (.inl i)).trans (tieL i true))
    · exact fun i ↦ (tieR i false).symm.trans ((ties (.inr i)).trans (tieR i true))
  · rintro ⟨⟨offL,tie1⟩,⟨offR,tie2⟩⟩
    constructor
    · rintro (i|i) hi
      · exact offL i hi
      · exact offR i hi
    · rintro (i|i)
      · exact (tieL i false).trans ((tie1 i).trans (tieL i true).symm)
      · exact (tieR i false).trans ((tie2 i).trans (tieR i true).symm)

end GroupOptimization.GeneralDeltaIP.RailRead
