import GeneralDeltaIP.FlagTangle.Split

/-! # A consistent choice of small shores from a lower-count bound -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Flag

open Finset Matrix Module Binary
open scoped Classical

variable {ι : Type} [Fintype ι] {U : Submodule (ZMod 2) (ι → ZMod 2)}
  {a L : ℕ}

omit [Fintype ι] in
theorem Tangle.lower {l : ℕ} {P : Set ι → Prop} (h : Tangle U L P)
    (hl : l ≤ L) : Tangle U l P :=
  ⟨fun X hx ↦ h.orient X (hx.trans hl),fun X Y Z hx hy hz ↦
    h.avoid X Y Z (hx.trans hl) (hy.trans hl) (hz.trans hl),h.single⟩

omit [Fintype ι] in
theorem regular_singleton (i : ι) (V : Submodule (ZMod 2) (↥({i} : Set ι) → ZMod 2)) :
    Regular V := by
  apply regularDistance_eq_zero_iff.mp
  have := regularDistance_le_corank V
  have := regularDistance_le_finrank V
  have : Fintype.card ↥({i} : Set ι) = 1 := by simp
  omega

/-- The two full-count minors must be on the same shore. On the other
shore both the projection and section have count zero. -/
theorem align {p q r s k : ℕ} (h₁ : p + s ≤ k) (h₂ : q + r ≤ k)
    (hp : k ≤ p ∨ k ≤ q) (hs : k ≤ r ∨ k ≤ s) :
    (p = 0 ∧ r = 0) ∨ (q = 0 ∧ s = 0) := by omega

theorem regular_side (ha : LowerCount U a) (hd : 2 * a + L < regularDistance U)
    (S : Set ι) (hl : cutOrder U S ≤ L) : Small U S ∨ Small U Sᶜ := by
  have hp : nonregularity U ≤ nonregularity (project U S) ∨
      nonregularity U ≤ nonregularity (project U Sᶜ) := by
    by_contra! h
    have := ha _ (.project .refl S) h.1
    have := ha _ (.project .refl Sᶜ) h.2
    have := (split U S).1
    omega
  have hs : nonregularity U ≤ nonregularity (sectionSpace U S) ∨
      nonregularity U ≤ nonregularity (sectionSpace U Sᶜ) := by
    by_contra! h
    have := ha _ (.sectionSpace .refl S) h.1
    have := ha _ (.sectionSpace .refl Sᶜ) h.2
    have := (split U S).2
    omega
  rcases align (concat U S) (concat_compl U S) hp hs with h | h
  · exact Or.inl ⟨(vanishing _).mp h.1,(vanishing _).mp h.2⟩
  exact Or.inr ⟨(vanishing _).mp h.1,(vanishing _).mp h.2⟩

theorem orientation : Orientation := by
  intro ι _ U a L ha hd
  refine ⟨?_,?_,fun i ↦ ⟨regular_singleton i _,regular_singleton i _⟩⟩
  · intro S hl
    constructor
    · intro hx hy
      have h := (split U S).1
      rw [hx.1.zero,hy.1.zero] at h
      omega
    exact (regular_side ha (by omega) S hl).resolve_right
  intro X Y Z hx hy _ hX hY hZ hc
  have := cover_cost hX.1 hY.1 hZ.1 hc
  omega

end GroupOptimization.GeneralDeltaIP.Flag
