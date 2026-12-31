import GeneralDeltaChallenges.PrefixSplits

/-! # The adjacent pairs separated by one split have a common endpoint -/

namespace GroupOptimization.GeneralDeltaIP.PrefixTest

open Relations

private theorem covers {I : Type} {y : Bits I} {u i j : I}
    (single : alone y u) (split : apart y i j) : u = i ∨ u = j := by
  have alt : ∀ a b c : ZMod 2, a ≠ b → a = c ∨ b = c := by decide
  exact (alt _ _ (y u) split).imp (fun e ↦ (single _ e).symm) (fun e ↦ (single _ e).symm)

theorem touchOf (sep : Separate) (uniq : Unique) : Touch := by
  rintro I A fam y hy u v i j ⟨x,hx,uv,thickX,xu,xv⟩ ⟨z,hz,ij,_,zi,zj⟩ first second
  rcases sep x y u v uv first (fam _ hx _ hy) (fam _ xu _ hy) (fam _ xv _ hy) with su | sv | xy
  · exact (covers su second).imp_right Or.inl
  · exact Or.inr (Or.inr (covers sv second))
  rcases sep z y i j ij second (fam _ hz _ hy) (fam _ zi _ hy) (fam _ zj _ hy) with si | sj | zy
  · rcases covers si first with h | h
    · exact .inl h.symm
    · exact .inr (.inr (.inl h.symm))
  · rcases covers sj first with h | h
    · exact .inr (.inl h.symm)
    · exact .inr (.inr (.inr h.symm))
  have xz : same x z := fun a b ↦ (xy a b).trans (zy a b).symm
  have alt : ∀ a b c : ZMod 2, b ≠ c → a = b ∨ a = c := by decide
  have diff : x i ≠ x j := fun e ↦ ij ((xz i j).mp e)
  have other : ∃ w, x w ≠ x u := ⟨v,Ne.symm uv⟩
  rcases alt (x u) (x i) (x j) diff with eq | eq
  · exact .inl (uniq x z u i xz thickX other eq (fam _ xu _ zi))
  · exact .inr (.inl (uniq x z u j xz thickX other eq (fam _ xu _ zj)))

theorem twoOf (touch : Touch) : Two := by
  intro n A fam y hy
  let B := {i : Fin n | witnessed A i.castSucc i.succ ∧ apart y i.castSucc i.succ}
  change B.ncard ≤ 2
  rcases B.eq_empty_or_nonempty with empty | ne
  · simp [empty]
  obtain ⟨i,hi,first⟩ := Set.exists_min_image B Fin.val B.toFinite ne
  have sub : Fin.val '' B ⊆ {i.val,i.val+1} := by
    rintro _ ⟨j,hj,rfl⟩
    have eq := touch A fam y hy _ _ _ _ hi.1 hj.1 hi.2 hj.2
    have le := first j hj
    simp only [Fin.ext_iff,Fin.val_castSucc,Fin.val_succ] at eq
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff]
    omega
  rw [← Set.ncard_image_of_injective (s := B) Fin.val_injective]
  refine (Set.ncard_le_ncard sub).trans ((Set.ncard_insert_le _ _).trans ?_)
  simp

end GroupOptimization.GeneralDeltaIP.PrefixTest
