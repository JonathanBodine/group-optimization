import GeneralDeltaIP.SparseRepair.Basic

/-! # A regular subspace with the same image and trivial kernel

Minimize the dimension while preserving the image. If a kernel word has
a nonzero entry, subtract multiples of that word to pin the entry without
affecting the image. Regularity is preserved by this coordinate operation.
-/

set_option autoImplicit false

namespace GroupOptimization.GeneralDeltaIP.RankError

open Binary Module

variable {ι E : Type} [Fintype ι] [AddCommGroup E] [Module (ZMod 2) E]
  {W : Submodule (ZMod 2) (ι → ZMod 2)}

omit [Fintype ι] in
private theorem pin_same_image (f : (ι → ZMod 2) →ₗ[ZMod 2] E)
    (x : ι → ZMod 2) (hx : x ∈ W) (hk : f x = 0) (a : ι) (ha : x a ≠ 0) :
    (pin W {a}).map f = W.map f := by
  apply le_antisymm (Submodule.map_mono (pin_le _ _))
  rintro _ ⟨y, hy, rfl⟩
  refine ⟨y - (y a / x a) • x, mem_pin.mpr ⟨W.sub_mem hy (W.smul_mem _ hx), ?_⟩, ?_⟩
  · intro b hb
    rw [Finset.mem_singleton.mp hb, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
      div_mul_cancel₀ _ ha, sub_self]
  · rw [map_sub, map_smul, hk, smul_zero, sub_zero]

theorem regular_same_image (hW : Regular W) (f : (ι → ZMod 2) →ₗ[ZMod 2] E) :
    ∃ P ≤ W, Regular P ∧ P.map f = W.map f ∧ finrank (ZMod 2) P = finrank (ZMod 2) (W.map f) := by
  classical
  have ex : ∃ n : ℕ, ∃ P ≤ W, Regular P ∧ P.map f = W.map f ∧ finrank (ZMod 2) P = n :=
    ⟨_, W, le_rfl, hW, rfl, rfl⟩
  obtain ⟨P, hPW, hP, hp, hn⟩ := Nat.find_spec ex
  have hker : P ⊓ LinearMap.ker f = ⊥ := by
    by_contra hne
    obtain ⟨x, ⟨hx, hk⟩, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
    obtain ⟨a, ha⟩ := Function.ne_iff.mp hx0
    have he := pin_same_image f x hx (LinearMap.mem_ker.mp hk) a ha
    have hmin : Nat.find ex ≤ finrank (ZMod 2) (pin P {a}) :=
      Nat.find_min' ex ⟨_, (pin_le P {a}).trans hPW, hP.pin _, he.trans hp, rfl⟩
    have hpin := Submodule.eq_of_le_of_finrank_le (pin_le P {a}) (hn.trans_le hmin)
    exact ha ((mem_pin.mp (hpin.ge hx)).2 a (Finset.mem_singleton_self _))
  have hr := finrank_map_add_finrank_inf_ker P f
  rw [hker, finrank_bot, add_zero, hp] at hr
  exact ⟨P, hPW, hP, hp, hr.symm⟩

end GroupOptimization.GeneralDeltaIP.RankError
