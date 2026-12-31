import GeneralDeltaChallenges.Shore
import GeneralDeltaIP.Profile.Replacement
import GeneralDeltaIP.Profile.Representative

/-! # Finite replacement in a minimum witness

Only the supported space on the replaced side needs cap one. The
binary projection must be regular, and both sections must be exact.
This makes the size argument independent of the preceding cap descent.
-/

namespace GroupOptimization.GeneralDeltaIP.Minimum

open Binary Cap Saturation Replication Separation

variable {X Y X' : Type} [Fintype X] [Fintype Y] [Fintype X'] {t D j : ℕ}

theorem Minimal.relabel {ι κ : Type} [Fintype ι] [Fintype κ]
    {L : Submodule ℚ (ι → ℚ)} (hm : Minimal D j L) (e : κ ≃ ι) :
    Minimal D j (copies L e) := by
  unfold Minimal
  rw [rho_copies e.surjective,modTwo_copies e.surjective,regularCost_equiv,Fintype.card_congr e]
  exact hm

theorem Minimal.exchange {P : Panel X t} {Q : Panel Y t} {P' : Panel X' t}
    (hm : Minimal D j (P.join Q)) (he : Q.Exterior) (hp : P.Bounded D)
    (hp' : P'.Bounded D) (hr : Regular P.side.space) (hr' : Regular P'.side.space)
    (heq : P'.profile = P.profile) : Nat.card X ≤ Nat.card X' := by
  obtain ⟨hs,hc⟩ := Panel.replacement P' P Q hp' hp hr' hr heq he
  have hρ : rho (P'.join Q) = rho (P.join Q) := by rw [rho,rho,hs]
  have hl := hm.2.2 (P'.join Q) (hρ.trans_le hm.1) (hm.2.1.trans_eq hc.symm)
  simpa [Nat.card_eq_fintype_card] using hl

theorem shoreBound : ShoreBound := by
  classical
  intro D
  obtain ⟨g,hg,hpos,rep⟩ := Panel.uniform_representatives D
  refine ⟨g,hg,hpos,?_⟩
  intro j ι _ L hm X _ ha hx hs hs'
  let e := Equiv.Set.sumCompl X
  have hl := hm.relabel e
  obtain ⟨P,Q,he,hL,hP,_,hX,_⟩ := coordinates _ _
    (exact_relabel L X hs hs') (rank_relabel L X)
  rw [← hL] at hl
  rw [left_relabel] at hP
  rw [modTwo_copies e.surjective,copies_inl_relabel] at hX
  have hb := P.bounded Q he (hP.symm ▸ ha) (rho_le_iff.mp hl.1)
  have hr : Regular P.side.space := hX.symm ▸ hx
  obtain ⟨X',_,P',hp',hr',heq,hsize⟩ := rep _ P hb hr
  exact (hl.exchange he hb hp' hr hr' heq).trans hsize

end GroupOptimization.GeneralDeltaIP.Minimum
