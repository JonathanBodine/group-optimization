import GeneralDeltaIP.DeviceClip.Results
import GeneralDeltaIP.DeviceClipRank.Results
import GeneralDeltaIP.DeviceCut.Results
import GeneralDeltaIP.DeviceNear.Results
import GeneralDeltaIP.DeviceRank.Results

/-! # Moving cut estimates from physical coordinates to marks -/

namespace GroupOptimization.GeneralDeltaIP.Device

open Relations Binary Module
open scoped Classical

variable {E M C : Type} [Fintype E] [Fintype M] [Fintype C]
    {t : E → C} {s : M → C} {Y U : Space E} {f : Bits E →ₗ[ZMod 2] Bits M}
    {g : ℕ → ℕ}

/-- A majority assignment works for either shore. After replacing the
physical cut order by the larger marked cut order, pay once for clipping. -/
theorem move_cuts (fr : Frame t s Y f) (real : Realizes Y f U) (mono : Monotone g)
    (K : Set E → ℕ → Prop) (L : ∀ {I : Type} [Fintype I], Space I → ℕ → Prop)
    (input : ∀ D, K D (g (cutOrder U D)) ∨ K Dᶜ (g (cutOrder U D)))
    (step : ∀ (A : Set M) (B : Set C) a b d, a ≤ b → K (t ⁻¹' B) a →
      distance (project (U.map f) A) (clipped U f (t ⁻¹' B) A) ≤ d →
      L (project (U.map f) A) (b+d)) :
    OnCuts (@L) (U.map f) (fun w ↦ g w + w) := by
  intro A
  obtain ⟨B,h⟩ := majority s (Y.map f) fr.shape A
  have le : U.map f ≤ Y.map f := Submodule.map_mono real.1
  have assign : Assigns (U.map f) A (s ⁻¹' B) :=
    ⟨fun x hx ↦ h.1 x (le hx),fun x hx ↦ h.2 x (le hx)⟩
  have bound := mono (expandCut t s Y f fr U real A B assign)
  rcases input (t ⁻¹' B) with left | right
  · exact .inl (step A B _ _ _ bound left (clipCost t s Y f fr U real A B assign))
  have rev : Assigns (U.map f) Aᶜ (s ⁻¹' Bᶜ) := by
    rw [Set.preimage_compl]
    exact ⟨assign.2,by rw [compl_compl,compl_compl]; exact assign.1⟩
  have cost := clipCost t s Y f fr U real Aᶜ Bᶜ rev
  rw [cutOrder_compl] at cost
  right
  convert step Aᶜ Bᶜ _ _ _ bound right cost using 1

theorem sizeToRank : SizeToRank := by
  intro E M C _ _ _ t s Y f fr U real g mono control
  apply move_cuts fr real mono (fun D a ↦ Nat.card D ≤ a) (@Tight)
    (fun D ↦ min_le_iff.mp (control D))
  intro A B a b d ab small cost
  have rank := (project U (t ⁻¹' B)).finrank_le
  rw [finrank_pi,← Nat.card_eq_fintype_card] at rank
  have tight : Tight (clipped U f (t ⁻¹' B) A) b :=
    .inl ((clipSize t s Y f fr U real A B).trans (rank.trans (small.trans ab)))
  rw [distance_comm] at cost
  exact tight.edit cost

theorem rankToNear : RankToNear := by
  intro E M C _ _ _ t s Y f fr U real g mono tight
  apply move_cuts fr real mono (fun D a ↦ Tight (project U D) a) (fun V b ↦ Near V b)
  · intro D
    exact (tight D).imp id fun h ↦ by
      convert h using 1
  intro A B a b d ab h cost
  obtain ⟨R,pieces,dist⟩ := clipRank t s Y f fr U real A B b (h.mono ab)
  exact ⟨R,pieces,(distance_triangle _ _ _).trans ((Nat.add_le_add cost dist).trans_eq
    (Nat.add_comm ..))⟩

end GroupOptimization.GeneralDeltaIP.Device
