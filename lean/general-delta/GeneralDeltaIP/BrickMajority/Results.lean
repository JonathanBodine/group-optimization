import GeneralDeltaChallenges.BrickArray

/-! # Propagation along rows and columns free of mixed bricks -/

namespace GroupOptimization.GeneralDeltaIP.Brick

variable {E : Type} {n : ℕ}

private theorem outside {A : Set (Fin n)} (small : A.ncard < n) : ∃ i, i ∉ A := by
  by_contra! all
  have eq : A = Set.univ := Set.eq_univ_of_forall all
  simp [eq] at small

private theorem line (b : Fin n → Set E) (S : Set E)
    (pure : ∀ j, ¬ b j ⊆ S → b j ⊆ Sᶜ)
    (meet : ∀ j l : Fin n, j.val + 1 = l.val → (b j ∩ b l).Nonempty)
    (i j : Fin n) : b i ⊆ S ↔ b j ⊆ S := by
  let o : Fin n := ⟨0,(Nat.zero_le i.val).trans_lt i.isLt⟩
  have all (k : ℕ) (hk : k < n) : b o ⊆ S ↔ b ⟨k,hk⟩ ⊆ S := by
    induction k with
    | zero => exact Iff.rfl
    | succ k ih =>
      let l : Fin n := ⟨k,by omega⟩
      obtain ⟨x,hx,hy⟩ := meet l ⟨k+1,hk⟩ rfl
      exact (ih l.isLt).trans ⟨fun h ↦ Classical.byContradiction fun bad ↦
        pure _ bad hy (h hx),fun h ↦ Classical.byContradiction fun bad ↦
        pure _ bad hx (h hy)⟩
  exact (all i i.isLt).symm.trans (all j j.isLt)

theorem majority : Majority := by
  intro E m n b arr S k few hm hn
  let A := Prod.fst '' mixed b S
  let B := Prod.snd '' mixed b S
  have ma : A.ncard ≤ k := le_trans Set.ncard_image_le few
  have mb : B.ncard ≤ k := le_trans Set.ncard_image_le few
  obtain ⟨r,hr⟩ := outside (ma.trans_lt hm)
  obtain ⟨c,hc⟩ := outside (mb.trans_lt hn)
  have pure (i j) (good : i ∉ A ∨ j ∉ B) (bad : ¬ b (i,j) ⊆ S) : b (i,j) ⊆ Sᶜ := by
    by_contra other
    have mix : (i,j) ∈ mixed b S := ⟨bad,other⟩
    exact good.elim (fun h ↦ h ⟨_,mix,rfl⟩) (fun h ↦ h ⟨_,mix,rfl⟩)
  have row (i) (hi : i ∉ A) (j) : b (i,j) ⊆ S ↔ b (i,c) ⊆ S :=
    line (fun l ↦ b (i,l)) S (fun l ↦ pure i l (.inl hi)) (arr.across i) j c
  have col (j) (hj : j ∉ B) (i) : b (i,j) ⊆ S ↔ b (r,j) ⊆ S :=
    line (fun l ↦ b (l,j)) S (fun l ↦ pure l j (.inr hj)) (fun a d ↦ arr.down a d j) i r
  have same (i j) (good : i ∉ A ∨ j ∉ B) : b (i,j) ⊆ S ↔ b (r,c) ⊆ S := by
    rcases good with hi | hj
    · exact (row i hi j).trans (col c hc i)
    exact (col j hj i).trans (row r hr j)
  by_cases h : b (r,c) ⊆ S
  · right
    refine ⟨A,B,ma,mb,fun i j bad ↦ ?_⟩
    rw [compl_compl] at bad
    exact ⟨Classical.byContradiction fun hi ↦ bad ((same i j (.inl hi)).mpr h),
      Classical.byContradiction fun hj ↦ bad ((same i j (.inr hj)).mpr h)⟩
  left
  refine ⟨A,B,ma,mb,fun i j bad ↦ ?_⟩
  have hit (good : i ∉ A ∨ j ∉ B) : False :=
    bad (pure i j good (fun sub ↦ h ((same i j good).mp sub)))
  exact ⟨Classical.byContradiction fun hi ↦ hit (.inl hi),
    Classical.byContradiction fun hj ↦ hit (.inr hj)⟩

end GroupOptimization.GeneralDeltaIP.Brick
