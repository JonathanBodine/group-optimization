import GeneralDeltaChallenges.PerimeterHue
import GeneralDeltaIP.PerimeterSchedule.Results

/-! # The end row of each strip attaches in exactly one direction -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Perimeter

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations BoxGrid Subdivision Switch Tracks

variable {E V W R J I : Type} {a z : E → V} {s t : V → ℕ}
    {N A B m n p k h d : ℕ} {u : PairIndex J → ℕ} {i : PairIndex J} {v : V}

variable {f : ℕ → Bool} {c : PairIndex J → ℕ → Bool}
    {C : Canvas a z s t A N f} {U : Schedule N u} {j : PairIndex J}

theorem hueEq : HueEq := by
  intro J V N A u c s t sched v i
  unfold hue
  split
  · rename_i h
    have ext (j) (b : chosen u c j (s v) (t v)) : extent u j (t v) :=
      b.elim Or.inr (fun w ↦ Or.inl w.1)
    constructor
    · intro eq
      cases Option.some.inj eq
      exact ⟨h.1,h.2.choose_spec⟩
    exact fun b ↦ congrArg some (unique N u sched _ _ _ (ext _ h.2.choose_spec) (ext _ b.2))
  rename_i h
  exact iff_of_false (by simp) (fun w ↦ h ⟨w.1,i,w.2⟩)

theorem endHue : EndHue := by
  intro J V N A u c s t sched v i small atEnd
  split
  · rename_i h
    obtain ⟨_,_,_,_,_,no,_⟩ := lengths N u sched i
    cases val : hue A u c s t v with
    | none => rfl
    | some j =>
      rcases ((hueEq N A u c s t sched v j).mp val).2 with hit|⟨hit,bad⟩
      · have same := unique N u sched i j (t v) (.inl atEnd) (.inr hit)
        subst j
        exact (no (atEnd ▸ hit)).elim
      have same := unique N u sched i j _ (.inl atEnd) (.inl hit)
      subst j
      contradiction
  rename_i ne
  exact (hueEq N A u c s t sched v i).mpr ⟨small,.inr ⟨atEnd,ne⟩⟩

theorem vacant (sched : Schedule N u) (op : openRow u (t v)) :
    hue A u c s t v = none := by
  cases val : hue A u c s t v with
  | none => rfl
  | some j =>
    have h := ((hueEq _ _ _ _ _ _ sched _ _).mp val).2
    exact (op j (h.elim Or.inr (fun w ↦ Or.inl w.1))).elim

private theorem piece {g : ℕ → Bool} {x : ℕ} {q : Bool}
    (cut : Cut A q g) (large : 4 ≤ A) (lo : 1 ≤ x) (hi : x ≤ A) :
    ∃ l r, l ≤ x ∧ x ≤ r ∧ 1 ≤ l ∧ r ≤ A ∧
      ((l = 1 ∧ q = g x) ∨ (l+1 ≤ A ∧ r = A)) ∧
      ∀ y, l ≤ y → y ≤ r → g y = g x := by
  rcases cut with full|⟨k,small,split⟩
  · exact ⟨1,A,lo,hi,le_rfl,le_rfl,.inr ⟨by omega,rfl⟩,fun y l r ↦
      (full y l r).trans (full x lo hi).symm⟩
  by_cases left : x ≤ k
  · refine ⟨1,k,lo,left,le_rfl,by omega,.inl ⟨rfl,?_⟩,?_⟩
    · rw [split x lo hi,ite_eq_left left]
    intro y ly hy
    rw [split y ly (by omega),split x lo hi,ite_eq_left hy,ite_eq_left left]
  refine ⟨k+1,A,by omega,hi,by omega,le_rfl,.inr ⟨by omega,rfl⟩,?_⟩
  intro y ly hy
  rw [split y (by omega) hy,split x lo hi,ite_eq_right (by omega),ite_eq_right left]

theorem exitRow : ExitRow := by
  intro E V J a z N A s t f u c sheet sched i cut v small atEnd w S flat
  obtain ⟨lo,hi,_,_,_,_,marked,other⟩ := lengths _ _ sched i
  obtain ⟨l,r,hx,hy,low,high,how,all⟩ :=
    piece cut sheet.wide (sheet.bounds v).1 small
  have here : box s t l r (u i) (u i) ⊆ S := by
    rintro y ⟨left,right,h,k⟩
    have fit := right.trans high
    refine ⟨show s y ≤ A+4 by omega,?_⟩
    rw [endHue _ _ _ _ _ _ sched v i small atEnd,
      endHue _ _ _ _ _ _ sched y i fit (le_antisymm k h),all _ left right]
  have there : box s t 1 A (nextRow (u i) (c i (s v))) (nextRow (u i) (c i (s v))) ⊆ S := by
    rintro y ⟨_,bound,h,k⟩
    have ht := le_antisymm k h
    refine ⟨show s y ≤ A+4 by omega,?_⟩
    rw [endHue _ _ _ _ _ _ sched v i small atEnd]
    split
    · rename_i hit
      rw [hit] at ht
      exact vacant sched (ht.symm ▸ other)
    rename_i miss
    have bit : c i (s v) = !i.2 := by
      revert miss
      cases c i (s v) <;> cases i.2 <;> simp
    rw [bit] at ht
    exact (hueEq _ _ _ _ _ _ sched _ i).mpr ⟨bound,.inl (ht.symm ▸ marked)⟩
  obtain ⟨y,hy,same⟩ := sheet.attach _ lo hi w S _ v l r atEnd hx hy low high how here there flat
  exact ⟨y,there hy,same,hy.2.1,le_antisymm hy.2.2.2 hy.2.2.1⟩

end GroupOptimization.GeneralDeltaIP.Perimeter
