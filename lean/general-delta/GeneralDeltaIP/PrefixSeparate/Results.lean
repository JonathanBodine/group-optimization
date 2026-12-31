import GeneralDeltaChallenges.PrefixSplits

/-! # Compatible splits after changing one position -/

namespace GroupOptimization.GeneralDeltaIP.PrefixTest

open Relations

variable {I : Type} {x y : Bits I} {u v : I}

private theorem eitherBit {a b : ZMod 2} (ne : a ≠ b) (c : ZMod 2) : c = a ∨ c = b :=
  (by decide : ∀ a b c : ZMod 2, a ≠ b → c = a ∨ c = b) a b c ne

private theorem flipBit {a b : ZMod 2} (ne : a ≠ b) : a + 1 = b :=
  (by decide : ∀ a b : ZMod 2, a ≠ b → a+1 = b) a b ne

private theorem four (ok : compatible x y) {a b c d : ZMod 2} (ab : a ≠ b) (cd : c ≠ d)
    (ac : ∃ i, x i = a ∧ y i = c) (ad : ∃ i, x i = a ∧ y i = d)
    (bc : ∃ i, x i = b ∧ y i = c) (bd : ∃ i, x i = b ∧ y i = d) : False := by
  apply ok
  intro s t
  rcases eitherBit ab s with rfl | rfl <;> rcases eitherBit cd t with rfl | rfl
  · exact ac
  · exact ad
  · exact bc
  · exact bd

private theorem isolated (hx : apart x u v) (hy : apart y u v)
    (ok : compatible x y) (flip : compatible (change x u) y)
    (i : I) (xi : x i = x u) (yi : y i = y v) : alone y u := by
  intro j yj
  by_contra ju
  have iu : i ≠ u := fun eq ↦ hy ((congrArg y eq.symm).trans yi)
  have vu : v ≠ u := fun eq ↦ hx (congrArg x eq.symm)
  rcases eitherBit hx (x j) with xj | xj
  · exact four flip hx hy ⟨j, by simpa [change,ju] using xj, yj⟩
      ⟨i, by simpa [change,iu] using xi, yi⟩ ⟨u, by simpa [change] using flipBit hx, rfl⟩
      ⟨v, by simp [change,vu], rfl⟩
  · exact four ok hx hy ⟨u,rfl,rfl⟩ ⟨i,xi,yi⟩ ⟨j,xj,yj⟩ ⟨v,rfl,rfl⟩

theorem separate : Separate := by
  intro I x y u v hx hy ok flipU flipV
  by_cases au : alone y u
  · exact .inl au
  by_cases av : alone y v
  · exact .inr (.inl av)
  have sides (i : I) : (x i = x u ∧ y i = y u) ∨ (x i = x v ∧ y i = y v) := by
    rcases eitherBit hx (x i) with xi | xi <;> rcases eitherBit hy (y i) with yi | yi
    · exact .inl ⟨xi,yi⟩
    · exact (au (isolated hx hy ok flipU i xi yi)).elim
    · exact (av (isolated (u := v) (v := u) (Ne.symm hx) (Ne.symm hy) ok flipV i xi yi)).elim
    · exact .inr ⟨xi,yi⟩
  refine .inr (.inr ?_)
  intro i j
  unfold apart at hx hy
  rcases sides i with ⟨xi,yi⟩ | ⟨xi,yi⟩ <;> rcases sides j with ⟨xj,yj⟩ | ⟨xj,yj⟩ <;>
    simp [xi,yi,xj,yj,hx,hy,Ne.symm hx,Ne.symm hy]

theorem uniqueRemoval : Unique := by
  rintro I x y u v sameXY large ⟨w,hw⟩ uv ok
  by_contra ne
  obtain ⟨i,iu,iv,hi⟩ := large u v
  have wu : w ≠ u := fun eq ↦ hw (congrArg x eq)
  have wv : w ≠ v := fun eq ↦ hw ((congrArg x eq).trans uv.symm)
  have yw : y u ≠ y w := fun eq ↦ hw ((sameXY u w).mpr eq).symm
  have yv := (sameXY u v).mp uv
  apply four ok (Ne.symm hw) yw
  · exact ⟨i, by simp [change,iu,hi], by simp [change,iv,(sameXY i u).mp hi]⟩
  · exact ⟨v, by simp [change,Ne.symm ne,uv], by simp [change,← yv,flipBit yw]⟩
  · exact ⟨u, by simp [change,flipBit (Ne.symm hw)], by simp [change,ne]⟩
  · exact ⟨w, by simp [change,wu], by simp [change,wv]⟩

end GroupOptimization.GeneralDeltaIP.PrefixTest
