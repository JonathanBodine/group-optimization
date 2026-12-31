import GeneralDeltaIP.Penalty.Convex
import GeneralDeltaIP.Penalty.Sites

/-! # Midpoint convexity of minimum penalized prices -/

namespace GroupOptimization.GeneralDeltaIP.Gain

open Matrix

variable {N h r m : ℕ} {G : Type} [AddCommGroup G]
  {T : Matrix (Fin h) (Fin N) ℤ} {W : Matrix (Fin r) (Fin N) ℤ}
  {γ : Fin N → G} {f : Fin h → ℤ} {t : Fin r → ℤ} {g : G}
  {a b z : Fin r → ℤ} {x y : Fin N → ℤ}

theorem Site.midpoint (hx : Site T W γ m f t g a x) (hy : Site T W γ m f t g b y)
    (hh : Halves T W γ m) (he : a + b = (2 : ℤ) • z) :
    ∃ u v, Site T W γ m f t g z u ∧ Site T W γ m f t g z v ∧ u + v = x + y ∧
      ∀ i, min (x i) (y i) ≤ u i ∧ u i ≤ max (x i) (y i) := by
  have he' : b - a = (2 : ℤ) • (z - a) := by
    rw [two_smul] at he
    rw [two_smul]
    exact sub_eq_iff_eq_add.mpr (by rw [sub_add_sub_comm, ← he]; abel)
  have hgain : W *ᵥ (y - x) = (2 * (m : ℤ)) • (z - a) := by
    rw [mulVec_sub,hy.2.2,hx.2.2,add_sub_add_left_eq_sub,← smul_sub,he',
      ← mul_smul,mul_comm]
  obtain ⟨v,hv,hl,hw,hd⟩ := hh (y-x) (z-a)
    (by rw [mulVec_sub,hy.1,hx.1,sub_self])
    (by rw [label_sub,hy.2.1,hx.2.1,sub_self]) hgain
  have he'' : b - (z - a) = z := by
    rw [two_smul] at he
    rw [sub_sub_eq_add_sub, add_comm b a, he, add_sub_cancel_right]
  refine ⟨x + v,y - v,⟨?_,?_,?_⟩,⟨?_,?_,?_⟩,by abel,?_⟩
  · rw [mulVec_add,hx.1,hv,add_zero]
  · rw [label_add,hx.2.1,hl,add_zero]
  · rw [mulVec_add,hx.2.2,hw,add_assoc,← smul_add,add_sub_cancel]
  · rw [mulVec_sub,hy.1,hv,sub_zero]
  · rw [label_sub,hy.2.1,hl,sub_zero]
  · rw [mulVec_sub,hy.2.2,hw,add_sub_assoc,← smul_sub,he'']
  · intro i
    have h := hd i
    simp only [Pi.sub_apply, Pi.add_apply] at h ⊢
    omega

theorem minima : Minima := by
  rintro N h r G _ _ T W γ d m f t g I c hW hm hh ⟨z,x,hx⟩
  choose F hf hmin using fun u ↦ Site.minimum (hx.reach hW hm u) I c
  refine ⟨F,fun u ↦ ⟨hf u,hmin u⟩,?_⟩
  intro a b s hs
  obtain ⟨x,hx,ex⟩ := hf a
  obtain ⟨y,hy,ey⟩ := hf b
  obtain ⟨u,v,hu,hv,he,hd⟩ := hx.midpoint hy hh hs
  rw [two_mul,ex,ey]
  exact (add_le_add (hmin s u hu) (hmin s v hv)).trans
    (price_between I c x y u v he hd)

end GroupOptimization.GeneralDeltaIP.Gain
