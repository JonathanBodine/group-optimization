import GeneralDeltaChallenges.PortVolumes

/-! # Replacing a missing triangular column in a nonsingular minor -/

namespace GroupOptimization.GeneralDeltaIP.PortMinor

open Matrix

variable {ι : Type} {D : Set (ι → ℚ)}

private theorem neg_permits {z : ι → ℚ} (h : permits D z) : permits D (-z) := by
  unfold permits at *
  rw [neg_eq_zero, neg_neg]
  exact h.imp_right Or.symm

private theorem repair (u v : ι → ℚ) (i j : Fin 3) (ne : i ≠ j)
    (ok : ∀ k, k ≠ i → permits D (trio u v k)) :
    ∃ c : ℚ, permits D (trio u v i + c • trio u v j) := by
  fin_cases i <;> fin_cases j <;> try exact (ne rfl).elim
  · exact ⟨1,by simpa [trio] using ok 2 (by decide)⟩
  · exact ⟨-1,by simpa [trio] using neg_permits (ok 1 (by decide))⟩
  · exact ⟨1,by simpa [trio,add_comm] using ok 2 (by decide)⟩
  · exact ⟨-1,by simpa [trio,add_comm] using neg_permits (ok 0 (by decide))⟩
  · exact ⟨-1,by simpa [trio,add_comm,add_assoc,add_left_comm] using ok 1 (by decide)⟩
  · exact ⟨-1,by simpa [trio] using ok 0 (by decide)⟩

variable [Fintype ι] [DecidableEq ι]

private theorem exchangeCol (transfer : Permitted) {M : Matrix ι ι ℚ} (nz : M.det ≠ 0)
    {j k : ι} (ne : j ≠ k) (rest : ∀ l, l ≠ j → permits D (M.col l))
    (c : ℚ) (good : permits D (M.col j + c • M.col k)) : |M.det| ∈ volumes D := by
  let z := M.col j + c • M.col k
  have dup : (M.updateCol j (M.col k)).det = 0 := by
    exact det_zero_of_column_eq ne (fun i ↦ by simp [updateCol_ne ne.symm])
  have same : M.updateCol j (M.col j) = M := by
    ext i l
    by_cases e : l = j <;> simp [e, updateCol_ne]
  have eq : (M.updateCol j z).det = M.det := by
    unfold z
    rw [det_updateCol_add,det_updateCol_smul,dup,same,mul_zero,add_zero]
  rw [← eq]
  apply transfer (eq.symm ▸ nz)
  intro l
  by_cases e : l = j
  · subst l
    have : (M.updateCol j z).col j = z := funext fun _ ↦ by simp
    exact this.symm ▸ good
  have : (M.updateCol j z).col l = M.col l := funext fun _ ↦ by simp [updateCol_ne e]
  rw [this]
  exact rest l e

theorem exchangeOf (transfer : Permitted) : Exchange := by
  rintro ι _ _ u v W S M ⟨a,b,ab,ha,hb⟩ nz cols ⟨s,t,st,hs,ht⟩
  by_cases all : ∀ j, permits (W ∪ S) (M.col j)
  · exact transfer nz all
  push Not at all
  obtain ⟨j,bad⟩ := all
  have lift (z) (h : permits W z) : permits (W ∪ S) z :=
    h.imp_right (Or.imp Or.inl Or.inl)
  obtain ⟨i,hi⟩ := (cols j).resolve_right fun h ↦ bad (.inr (.inl (.inr h)))
  have ia : i ≠ a := fun e ↦ bad (hi ▸ e.symm ▸ lift _ ha)
  have ib : i ≠ b := fun e ↦ bad (hi ▸ e.symm ▸ lift _ hb)
  have ok (k) (ne : k ≠ i) : permits (W ∪ S) (trio u v k) := by
    have three : ∀ i a b k : Fin 3, i ≠ a → i ≠ b → a ≠ b → k ≠ i → k = a ∨ k = b := by decide
    rcases three i a b k ia ib ab ne with rfl|rfl
    · exact lift _ ha
    exact lift _ hb
  have diff (l) (ne : l ≠ j) (d) (hd : trio u v d = M.col l) : d ≠ i := by
    rintro rfl
    exact nz (det_zero_of_column_eq ne (fun r ↦ congrFun (hd.symm.trans hi) r))
  have rest (l) (ne : l ≠ j) : permits (W ∪ S) (M.col l) := by
    rcases cols l with ⟨d,hd⟩ | h
    · exact hd ▸ ok d (diff l ne d hd)
    exact .inr (.inl (.inr h))
  have alt : ∃ k, k ≠ j ∧ M.col k ∈ Set.range (trio u v) := by
    by_cases e : s = j
    · subst s
      exact ⟨t,st.symm,ht⟩
    exact ⟨s,e,hs⟩
  obtain ⟨k,ne,d,hd⟩ := alt
  obtain ⟨c,good⟩ := repair u v i d (diff k ne d hd).symm ok
  rw [hi,hd] at good
  exact exchangeCol transfer nz ne.symm rest c good

end GroupOptimization.GeneralDeltaIP.PortMinor
