import GroupOptimization.Minimization.Loops

/-!
# Boolean tests, finite quantification and conversion of indices
-/

namespace GroupOptimization.GroupSFM.Machine

open GroupOptimization.RationalTape

namespace Run

variable {Ω : Type*} {E : Env Ω} {n : Ω → ℕ} {P Q : Ω → ℕ → Prop}

variable {A B : Ω → Prop} [DecidablePred A] [DecidablePred B]

theorem iff (h : Run E (fun u ↦ Value.bit (decide (A u))) P)
    (he : ∀ u, A u ↔ B u) : Run E (fun u ↦ .bit (decide (B u))) P :=
  h.congr fun u ↦ by simp [he u]

theorem neg (h : Run E (fun u ↦ .bit (decide (A u))) P) :
    Run E (fun u ↦ .bit (decide (¬ A u))) P :=
  h.not.congr fun _ ↦ by simp

theorem conj (h : Run E (fun u ↦ .bit (decide (A u))) P)
    (k : Run E (fun u ↦ .bit (decide (B u))) Q) :
    SP E (fun u ↦ .bit (decide (A u ∧ B u))) :=
  (h.and k).congr fun _ ↦ by simp

theorem disj (h : Run E (fun u ↦ .bit (decide (A u))) P)
    (k : Run E (fun u ↦ .bit (decide (B u))) Q) :
    SP E (fun u ↦ .bit (decide (A u ∨ B u))) :=
  (h.or k).congr fun _ ↦ by simp

theorem imp (h : Run E (fun u ↦ .bit (decide (A u))) P)
    (k : Run E (fun u ↦ .bit (decide (B u))) Q) :
    SP E (fun u ↦ .bit (decide (A u → B u))) :=
  (h.neg.disj k).iff fun _ ↦ (imp_iff_not_or).symm

theorem holds {v : Ω → Bool} (h : Run E (fun u ↦ .bit (v u)) P) :
    Run E (fun u ↦ .bit (decide (v u = true))) P :=
  h.congr fun _ ↦ by simp

theorem falsity {v : Ω → Bool} (h : Run E (fun u ↦ .bit (v u)) P) :
    Run E (fun u ↦ .bit (decide (v u = false))) P :=
  h.not.congr fun _ ↦ by simp

theorem eqQ {a b : Ω → ℚ} (h : Run E (fun u ↦ .rat (a u)) P)
    (k : Run E (fun u ↦ .rat (b u)) Q) :
    SP E (fun u ↦ .bit (decide (a u = b u))) :=
  ((h.leQ k).conj (k.leQ h)).iff fun _ ↦ le_antisymm_iff.symm

theorem ltQ {a b : Ω → ℚ} (h : Run E (fun u ↦ .rat (a u)) P)
    (k : Run E (fun u ↦ .rat (b u)) Q) :
    SP E (fun u ↦ .bit (decide (a u < b u))) :=
  (k.leQ h).neg.iff fun _ ↦ not_le

theorem le {m : Ω → ℕ} (h : Run E (fun u ↦ .idx (n u)) P)
    (k : Run E (fun u ↦ .idx (m u)) Q) :
    SP E (fun u ↦ .bit (decide (n u ≤ m u))) :=
  (k.lt h).neg.iff fun _ ↦ not_lt

theorem eqFin {i j : ∀ u, Fin (n u)} (h : Run E (fun u ↦ .idx (i u).val) P)
    (k : Run E (fun u ↦ .idx (j u).val) Q) :
    SP E (fun u ↦ .bit (decide (i u = j u))) :=
  (h.eq k).iff fun _ ↦ Fin.ext_iff.symm

theorem castQ (h : Run E (fun u ↦ .idx (n u)) P) :
    SP E (fun u ↦ .rat (n u)) := by
  refine h.fold (s := fun _ i ↦ .rat i) ?_ ?_ ?_
  · simpa using zeroQ E
  · constructor
    · exact .const 1
    · refine ((Small.of_time (h.idx_time.pull Sigma.fst)).add (.const 2)).mono fun i ↦ ?_
      simp only [Value.width, ratSize, Rat.num_natCast, Int.natAbs_natCast, Rat.den_natCast]
      have := Nat.size_le_self i.2.val
      have : (1 : ℕ).size = 1 := by decide
      omega
  · intro D _ _ hs
    exact (hs.addQ (oneQ D)).congr fun i ↦ by simp

variable {R : ∀ u, Fin (n u) → Prop} [∀ u, DecidablePred (R u)]

omit [∀ u, DecidablePred (R u)] in
private theorem exists_step (u : Ω) (i : Fin (n u)) :
    (∃ j, j.val < i.val + 1 ∧ R u j) ↔ (∃ j, j.val < i.val ∧ R u j) ∨ R u i := by
  constructor
  · rintro ⟨j, hj, h⟩
    by_cases hji : j = i
    · exact .inr (hji ▸ h)
    · have := mt Fin.ext hji
      exact .inl ⟨j, by omega, h⟩
  · rintro (⟨j, hj, h⟩ | h)
    · exact ⟨j, by omega, h⟩
    · exact ⟨i, by omega, h⟩

theorem any (count : Run E (fun u ↦ .idx (n u)) P)
    (body : ∀ D : Env (Steps n), Lift D E Sigma.fst → SP D (fun i ↦ .idx i.2.val) →
      SP D (fun i ↦ .bit (decide (R i.1 i.2)))) :
    SP E (fun u ↦ .bit (decide (∃ i, R u i))) := by
  let s := fun (u : Ω) (k : ℕ) ↦ Value.bit (decide (∃ i : Fin (n u), i.val < k ∧ R u i))
  have init : SP E (fun u ↦ s u 0) := (no E).congr fun _ ↦ by simp [s]
  have store : Storage E n s (fun _ _ _ ↦ True) := ⟨.const 1, .const 0⟩
  refine (count.fold init store ?_).congr fun u ↦ ?_
  · intro D l hi hs
    unfold s at hs ⊢
    exact (hs.disj (body D l hi)).iff fun i ↦ (exists_step i.1 i.2).symm
  · simp [s]

theorem all (count : Run E (fun u ↦ .idx (n u)) P)
    (body : ∀ D : Env (Steps n), Lift D E Sigma.fst → SP D (fun i ↦ .idx i.2.val) →
      SP D (fun i ↦ .bit (decide (R i.1 i.2)))) :
    SP E (fun u ↦ .bit (decide (∀ i, R u i))) := by
  have h := count.any (R := fun u i ↦ ¬ R u i) fun D l hi ↦ (body D l hi).neg
  exact h.neg.iff fun _ ↦ by simp

end Run

end GroupOptimization.GroupSFM.Machine
