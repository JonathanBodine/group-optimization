import GeneralDeltaIP.Flags.Grade

/-! # Counting nonregular layers without assuming a strict flag -/

namespace GroupOptimization.GeneralDeltaIP.Flag

open Binary

variable {ι : Type} (U : Submodule (ZMod 2) (ι → ZMod 2))

/-- The one-step flag works also on the empty ground set. -/
theorem counts_nonempty : (counts U).Nonempty := by
  let F := fun i : ℕ ↦ if i = 0 then (∅ : Set ι) else Set.univ
  have hm : Monotone F := by
    intro i j hij
    by_cases hi : i = 0
    · simp [F,hi]
    have hj : j ≠ 0 := by omega
    simp [F,hj]
  exact ⟨_,1,F,le_rfl,hm,by simp [F],by simp [F],rfl⟩

variable [Fintype ι]

/-- Absorb skipped layers into intervals ending just after each chosen layer.
The resulting chain may stop before the whole ground set. -/
theorem chain_of_bad {F : ℕ → Set ι} (hF : Monotone F) (k : ℕ) :
    ∃ G : ℕ → Set ι, Monotone G ∧
      ∀ i, i < (bad U F k).card → ¬ Regular (grade U (G i) (G (i+1))) := by
  classical
  let T := bad U F k
  let e : Fin T.card ↪o ℕ := T.orderEmbOfFin rfl
  let G := fun i : ℕ ↦ {x | ∃ j : Fin T.card, j.val < i ∧ x ∈ F (e j + 1)}
  have hm : Monotone G := by
    rintro i i' hii' x ⟨j,hj,hx⟩
    exact ⟨j,hj.trans_le hii',hx⟩
  refine ⟨G,hm,fun i hi ↦ ?_⟩
  let t : Fin T.card := ⟨i,hi⟩
  have hn : ¬ Regular (grade U (F (e t)) (F (e t + 1))) :=
    (Finset.mem_filter.mp (T.orderEmbOfFin_mem rfl t)).2
  refine nonregular_superinterval U ?_ (hF (Nat.le_succ _)) ?_ hn
  · rintro x ⟨j,hj,hx⟩
    exact hF (Nat.succ_le_of_lt (e.strictMono (show j < t from hj))) hx
  exact fun _ hx ↦ ⟨t,Nat.lt_succ_self i,hx⟩

/-- A bound on chains of nonregular intervals controls every ordinary flag,
including flags with repetitions and arbitrarily many regular layers. -/
theorem bound_of_chains {b : ℕ}
    (h : ∀ (G : ℕ → Set ι) (k : ℕ), Monotone G →
      (∀ i, i < k → ¬ Regular (grade U (G i) (G (i+1)))) → k ≤ b) :
    ∀ t ∈ counts U, t ≤ b := by
  rintro _ ⟨k,F,_,hF,_,_,rfl⟩
  obtain ⟨G,hG,hbad⟩ := chain_of_bad U hF k
  exact h G _ hG hbad

omit [Fintype ι] in
/-- Nonregularity forces at least one label in the layer. -/
theorem strict_of_nonregular {A B : Set ι} (hAB : A ⊆ B)
    (h : ¬ Regular (grade U A B)) : A ⊂ B := by
  refine ⟨hAB,fun hBA ↦ h ?_⟩
  have hz : grade U A B = ⊥ := by
    apply eq_bot_iff.mpr
    intro x _
    rw [Submodule.mem_bot]
    exact funext fun i ↦ (i.2.2 (hBA i.2.1)).elim
  rw [hz]
  exact regular_bot

theorem counts_bdd : BddAbove (counts U) := by
  classical
  refine ⟨Fintype.card ι,bound_of_chains U ?_⟩
  intro F k hF hn
  have hs (i : ℕ) (hi : i ≤ k) : i ≤ (F i).toFinset.card := by
    induction i with
    | zero => exact Nat.zero_le _
    | succ i ih =>
      have hlt := strict_of_nonregular U (hF (Nat.le_succ i)) (hn i hi)
      exact Nat.succ_le_of_lt ((ih (by omega)).trans_lt
        (Finset.card_lt_card (by simpa using hlt)))
  exact (hs k le_rfl).trans (Finset.card_le_univ _)

theorem nonregularity_mem : nonregularity U ∈ counts U :=
  Nat.sSup_mem (counts_nonempty U) (counts_bdd U)

theorem bad_le {F : ℕ → Set ι} {k : ℕ} (hk : 1 ≤ k) (hm : Monotone F)
    (h₀ : F 0 = ∅) (h₁ : F k = Set.univ) :
    (bad U F k).card ≤ nonregularity U :=
  le_csSup (counts_bdd U) ⟨k,F,hk,hm,h₀,h₁,rfl⟩

end GroupOptimization.GeneralDeltaIP.Flag
