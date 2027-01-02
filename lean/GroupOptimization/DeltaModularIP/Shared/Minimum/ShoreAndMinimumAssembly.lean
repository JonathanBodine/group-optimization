import GroupOptimization.DeltaModularIP.Shared.Minimum.Family
import GroupOptimization.DeltaModularIP.Shared.Panel.ProfileTransfer

/-! # Finite replacement in a minimum witness

Only the supported space on the replaced side needs cap one. The
binary projection must be regular, and both sections must be exact.
This makes the size argument independent of the preceding cap descent.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Minimum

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

/-- Exchange bounds the label count on the regular side, for arbitrary
cost thresholds, whenever the two section identities hold. -/
theorem shoreBound :
    open Triangular in
    ∀ D : ℕ, ∃ g : ℕ → ℕ, Monotone g ∧ (∀ t, 0 < g t) ∧
      ∀ (j : ℕ) {ι : Type} [Fintype ι] (L : Submodule ℚ (ι → ℚ)), Minimal D j L →
      ∀ (X : Set ι) [Fintype X], AtMost (sectionSpace L X) 1 →
        Regular (project (modTwo L) X) →
        sectionSpace (modTwo L) X = modTwo (sectionSpace L X) →
        sectionSpace (modTwo L) Xᶜ = modTwo (sectionSpace L Xᶜ) →
        Nat.card X ≤ g (cutOrder L X) := by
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

end GroupOptimization.DeltaModularIP.Shared.Minimum

/-! # Failure of bounded distance forces a uniformly controlled family -/

namespace GroupOptimization.DeltaModularIP.Shared.Minimum

/-- The minimum-size argument. -/
theorem obstructionFamily :
    open Binary Cap Saturation Triangular in
    ¬ BoundedDistance →
      ∃ (D : ℕ) (g : ℕ → ℕ), 2 ≤ D ∧ Monotone g ∧ (∀ t, 0 < g t) ∧
      ∀ k : ℕ, ∃ (ι : Type) (_ : Fintype ι) (L : Submodule ℚ (ι → ℚ)),
        Minimal D (2 * k) L ∧
        ∀ U ∈ ({modTwo L, dual (modTwo L)} : Set (Submodule (ZMod 2) (ι → ZMod 2))),
          k ≤ regularDistance U ∧ tau U ≤ Nat.log 2 D ∧ Controlled U g := obstructionFamily_of_shore shoreBound

end GroupOptimization.DeltaModularIP.Shared.Minimum
