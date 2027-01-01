import GeneralDeltaIP.AstraPacking.Quotient

/-! # Simultaneous induction on group and spectrum cardinalities -/

noncomputable section
namespace GroupOptimization.GeneralDeltaIP.AstraPacking.Word
open Matrix Finset Gain
open scoped Classical

variable {N h n e b l : ℕ} {G : Type} [AddCommGroup G]
  {T : Matrix (Fin h) (Fin N) ℤ}

theorem restrict_budget {q J r : ℕ} (h : UniformBooks q J r) (le : n ≤ q) :
    UniformBooks n J r := by
  intro G _ _ card S H groups I _ a B d shape rule R _ z τ w ker ok mark nn load
  refine h (card.trans le) S H groups B d shape rule z τ w ker ok mark nn ?_
  intro i
  refine (load i).trans (Nat.cast_le.mpr ?_)
  unfold budget threshold rate stock reach off sq
  gcongr

theorem inductionBound (books : AllBooks) (n : ℕ) : ∃ k, Small n k := by
  induction n with
  | zero =>
    refine ⟨0,?_⟩
    intro G _ _ N h T tu γ H groups size
    have := Fintype.card_pos (α := G)
    omega
  | succ n ih =>
    obtain ⟨k,ih⟩ := ih
    obtain ⟨J,localBound⟩ := books (n+1)
    obtain ⟨r,bound⟩ := localBound (budget (n+1) J)
    refine ⟨max k (max r (expense k (n+1) J)),?_⟩
    intro G _ _ N h T tu γ H groups size
    intro I _ x w ok nn load
    by_cases rigid : Rigid (spectrum T γ)
    · have small : Below (spectrum T γ) H k := by
        intro N' h' U u δ strict
        have lt := Set.ncard_lt_ncard strict
        intro R _ z p
        exact ih U u δ H (fun K hK ↦ groups K (hK.trans strict.1)) (by omega) z p
      have le : Fintype.card G ≤ n+1 := by omega
      refine (bounded (restrict_budget bound le) tu groups small rigid x w ok nn load).trans
        (Nat.cast_le.mpr (le_max_of_le_right (max_le_max le_rfl ?_)))
      unfold expense threshold rate stock reach off sq
      gcongr
    exact (smaller ih tu groups size rigid x w ok nn load).trans (Nat.cast_le.mpr (le_max_left _ _))

theorem wordBound (books : AllBooks) : WordBound := by
  intro q
  obtain ⟨k,ih⟩ := inductionBound books (q+q)
  refine ⟨k,?_⟩
  intro G _ _ card N h T tu γ H groups
  apply ih T tu γ H groups
  have : (spectrum T γ).ncard ≤ Fintype.card G := by
    simpa [Nat.card_eq_fintype_card] using Set.ncard_le_ncard (Set.subset_univ (spectrum T γ))
  omega

end GroupOptimization.GeneralDeltaIP.AstraPacking.Word
