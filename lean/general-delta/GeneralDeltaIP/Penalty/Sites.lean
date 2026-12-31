import GeneralDeltaIP.Penalty.Bounds
import GeneralDeltaIP.Halving.Label
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Order.Int.LeastGreatest

/-! # Reaching all gain sites with the prescribed label -/

namespace GroupOptimization.GeneralDeltaIP.Gain

open Matrix

variable {N h r m d : ℕ} {G : Type} [AddCommGroup G] [Fintype G]
  {T : Matrix (Fin h) (Fin N) ℤ} {W : Matrix (Fin r) (Fin N) ℤ}
  {γ : Fin N → G} {f : Fin h → ℤ} {t : Fin r → ℤ} {g : G}
  {z : Fin r → ℤ} {x : Fin N → ℤ}

theorem factorial_kills (g : G) : (((Fintype.card G).factorial : ℕ) : ℤ) • g = 0 := by
  rw [Nat.cast_smul_eq_nsmul]
  obtain ⟨k,hk⟩ := Nat.dvd_factorial (Fintype.card_pos (α := G)) le_rfl
  rw [hk, mul_comm, mul_smul, card_nsmul_eq_zero, smul_zero]

/-- Full gain lattice at scale d! and group exponent dividing the group
order together suffice at every multiple of d! · a!. -/
theorem FullGains.zero_label (hW : FullGains T W d)
    (hm : d.factorial * (Fintype.card G).factorial ∣ m) (γ : Fin N → G)
    (u : Fin r → ℤ) :
    ∃ x, T *ᵥ x = 0 ∧ label γ x = 0 ∧ W *ᵥ x = (m : ℤ) • u := by
  obtain ⟨a,rfl⟩ := hm
  obtain ⟨v,hv,hw⟩ := hW ((a : ℤ) • u)
  refine ⟨(((Fintype.card G).factorial : ℕ) : ℤ) • v,?_,?_,?_⟩
  · rw [mulVec_smul, hv, smul_zero]
  · rw [label_smul, factorial_kills]
  · rw [mulVec_smul, hw, ← mul_smul, ← mul_smul, Nat.cast_mul, Nat.cast_mul,
      mul_comm (((Fintype.card G).factorial : ℕ) : ℤ)]

theorem Site.reach (hx : Site T W γ m f t g z x) (hW : FullGains T W d)
    (hm : d.factorial * (Fintype.card G).factorial ∣ m) (u : Fin r → ℤ) :
    ∃ y, Site T W γ m f t g u y := by
  obtain ⟨v,hv,hl,hg⟩ := hW.zero_label hm γ (u - z)
  refine ⟨x + v,?_,?_,?_⟩
  · rw [mulVec_add,hx.1,hv,add_zero]
  · rw [label_add,hx.2.1,hl,add_zero]
  · rw [mulVec_add,hx.2.2,hg,smul_sub,add_assoc,add_sub_cancel]

omit [Fintype G] in
theorem Site.minimum (hsite : ∃ x, Site T W γ m f t g z x) (I : Box N) (c : Fin N → ℤ) :
    ∃ F : ℤ, (∃ x, Site T W γ m f t g z x ∧ F = price I c x) ∧
      ∀ y, Site T W γ m f t g z y → F ≤ price I c y := by
  let P (b : ℤ) := ∃ x, Site T W γ m f t g z x ∧ b = price I c x
  obtain ⟨x,hx⟩ := hsite
  have hb : ∃ b, ∀ a, P a → b ≤ a := by
    refine ⟨-norm c,?_⟩
    rintro a ⟨y,_,rfl⟩
    exact price_bdd I c y
  obtain ⟨b,hb',hmin⟩ := Int.exists_least_of_bdd hb ⟨_,x,hx,rfl⟩
  exact ⟨b,hb',fun y hy ↦ hmin _ ⟨y,hy,rfl⟩⟩

end GroupOptimization.GeneralDeltaIP.Gain
