import GeneralDeltaChallenges.Three
import GeneralDeltaIP.One.Basic
import GeneralDeltaIP.Cores.Assembly

/-! # A proper minor on a failed three-connectivity test -/

namespace GroupOptimization.GeneralDeltaIP.Three

open Binary Cap Saturation

variable {ι κ : Type}
  {L : Submodule ℚ (ι → ℚ)} {M : Submodule ℚ (κ → ℚ)} {b : ℕ}

theorem Bound.minor (h : Bound L b) (hm : Minor L M) : Bound M b :=
  fun N hn ht ↦ h N (hm.trans hn) ht

variable [Fintype ι]

theorem labels (S : Set ι) : Nat.card S + Nat.card ↥(Sᶜ : Set ι) = Nat.card ι := by
  classical
  rw [← Nat.card_sum]
  exact Nat.card_congr (Equiv.Set.sumCompl S)

theorem proper (X : Set ι) [Fintype X] (ht : cutOrder L X ≤ 1)
    (hx : cutOrder L X < Nat.card X) (hp : rho (project L X) = 1)
    (hs : rho (sectionSpace L X) = 1) :
    ∃ (κ : Type) (_ : Fintype κ) (M : Submodule ℚ (κ → ℚ)),
      Minor L M ∧ Nat.card κ < Nat.card ι ∧ d₂ L ≤ d₂ M := by
  obtain ⟨κ,hκ,M,hm,hc,_,hd⟩ :=
    One.compression L X (rho_le_iff.mp hp.le) (rho_le_iff.mp hs.le) ht
  have := labels X
  exact ⟨κ,hκ,M,hm,by omega,hd⟩

/-- The additive charge in a two-child step is at most one. Neither
a charge nor a decrease in cap is required for the single-child step. -/
theorem step (h : ¬ ThreeConnected L) (hc : 4 ≤ Fintype.card ι) (hd : 1 < rho L) :
    (∃ (κ : Type) (_ : Fintype κ) (M : Submodule ℚ (κ → ℚ)),
      Minor L M ∧ Nat.card κ < Nat.card ι ∧ d₂ L ≤ d₂ M) ∨
    (∃ (κ η : Type) (_ : Fintype κ) (_ : Fintype η) (M : Submodule ℚ (κ → ℚ))
        (N : Submodule ℚ (η → ℚ)),
      Minor L M ∧ Minor L N ∧ Nat.card κ < Nat.card ι ∧ Nat.card η < Nat.card ι ∧
      rho M < rho L ∧ rho N < rho L ∧ d₂ L ≤ d₂ M + d₂ N + 1) := by
  classical
  obtain ⟨X,hX⟩ := not_forall.mp (mt (And.intro hc) h)
  have ht : cutOrder L X ≤ 1 := by omega
  have := labels X
  rcases descent_alternative L X hd with ⟨hp,hq⟩ | ⟨hs,ht'⟩ | ⟨_,_,hp,hs⟩ | ⟨_,_,hp,hs⟩
  · exact .inr ⟨_,_,inferInstance,inferInstance,_,_,.project .refl X,.project .refl Xᶜ,
      by omega,by omega,hp,hq,(d₂_le_project_add_cutOrder L X).trans (Nat.add_le_add_left ht _)⟩
  · exact .inr ⟨_,_,inferInstance,inferInstance,_,_,.sectionSpace .refl X,.sectionSpace .refl Xᶜ,
      by omega,by omega,hs,ht',(d₂_le_sectionSpace_add_cutOrder L X).trans
        (Nat.add_le_add_left ht _)⟩
  · exact .inl (proper Xᶜ (by rwa [cutOrder_compl]) (by rw [cutOrder_compl]; omega) hp hs)
  · exact .inl (proper X ht (by omega) hp hs)

end GroupOptimization.GeneralDeltaIP.Three
