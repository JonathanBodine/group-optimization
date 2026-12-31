import GeneralDeltaChallenges.Detection
import GeneralDeltaIP.Minors.Step
import GeneralDeltaIP.Splitting.Sum

/-! # Detecting a loss of rank after reduction

Extend a section word by zero and evaluate the functionals modulo two.
The integral section has zero image, while the section taken after
reduction maps onto all target words. The distance between the two
images therefore gives a lower bound on the section discrepancy.
-/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Gain

open Binary Saturation Splitting Cap Matrix Module

variable {N p : ℕ}

private def detectPad (S : Set (Fin N)) : (S → ZMod 2) →ₗ[ZMod 2] (Fin N → ZMod 2) where
  toFun := pad S
  map_add' := by
    intro x y
    funext i
    by_cases hi : i ∈ S <;> simp [pad,hi]
  map_smul' := by
    intro a x
    funext i
    by_cases hi : i ∈ S <;> simp [pad,hi]

private def detectMap (S : Set (Fin N)) (F : Matrix (Fin p) (Fin N) ℤ) :=
  (F.map (Int.castRingHom (ZMod 2))).mulVecLin.comp (detectPad S)

private theorem detect_eval (S : Set (Fin N)) (F : Matrix (Fin p) (Fin N) ℤ)
    (x : S → ZMod 2) (z : Fin N → ℤ) (eq : pad S x = fun i ↦ (z i : ZMod 2)) :
    detectMap S F x = fun j ↦ ((F *ᵥ z) j : ZMod 2) := by
  change F.map (Int.castRingHom (ZMod 2)) *ᵥ pad S x = _
  rw [eq]
  exact (funext ((Int.castRingHom (ZMod 2)).map_mulVec F z)).symm

theorem detect : Detect := by
  classical
  intro N p L S F vanish realize
  let U := modTwo (sectionSpace L S)
  let V := sectionSpace (modTwo L) S
  let f := detectMap S F
  have zero : U.map f = ⊥ := by
    apply eq_bot_iff.mpr
    rintro _ ⟨_, ⟨x,hx,rfl⟩, rfl⟩
    have kill := vanish (pad S x) ((pad_integral_iff x).mpr hx) (fun _ hi ↦ pad_off x hi)
    apply (Submodule.mem_bot _).mpr
    rw [show f = detectMap S F from rfl, detect_eval S F _ (pad S x), kill]
    · funext j
      simp
    funext i
    by_cases hi : i ∈ S <;> simp [pad,hi]
  have onto : V.map f = ⊤ := by
    apply eq_top_iff.mpr
    intro y _
    choose b hb using fun i ↦ ZMod.intCast_surjective (y i)
    obtain ⟨z,hz,even,hit⟩ := realize b
    let u := fun i ↦ (z i : ZMod 2)
    have off (i) (hi : i ∉ S) : u i = 0 := by
      apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mpr
      simpa using even_iff_two_dvd.mp (even i hi)
    refine ⟨fun i ↦ u i, (pad_mem_iff _).mp ?_, ?_⟩
    · rw [pad_restrict u off]
      exact ⟨z,hz,rfl⟩
    exact (detect_eval S F _ z (pad_restrict u off)).trans (by rw [hit]; exact funext hb)
  have gain : p ≤ distance U V := by
    have h := distance_map_le U V f
    rw [zero, onto, distance_of_le bot_le, finrank_bot, finrank_top, finrank_pi,
      Fintype.card_fin, Nat.sub_zero] at h
    exact h
  exact (Nat.pow_le_pow_right (by decide : 0 < 2) gain).trans
    ((Nat.le_mul_of_pos_right _ (rho_pos _)).trans (sectionSpace_distance_mul_cap L S))

end GroupOptimization.GeneralDeltaIP.Gain
