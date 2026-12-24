import TrimodularIP.Representatives.Graph

/-!
# Exchange bounds on ordinary circuits

In the working space, use the third color form itself as the representative
of the character when p = 3. When p = 2 the parity of the number of marks
represents the character. These are consequences of (C1)–(C2) and the
identities in Lemma 4.3, recorded separately from (C3)–(C4).
-/

set_option autoImplicit false

namespace GroupOptimization.TrimodularIP.Representatives

open Matrix Finset Function Circuits Sites

variable {ι κ : Type} [Fintype ι] [Fintype κ]
  {V : Submodule ℝ (ι → ℝ)} {F : κ → ι → ℤ} {a b j : κ}
  {h q : ι → ℤ} {p : ℕ}

def markCount (F : κ → ι → ℤ) (q : ι → ℤ) : ℤ := ∑ j, |F j ⬝ᵥ q|

/-- Balanced subsets are neutral on their full supported lattice. -/
def Balanced (V : Submodule ℝ (ι → ℝ)) (p : ℕ) (h : ι → ℤ) (B : Set ι) : Prop :=
  ∀ v : ι → ℤ, realVec v ∈ V → support v ⊆ B → (p : ℤ) ∣ h ⬝ᵥ v

/-- The precise numerical input to Appendix B.2 on the working kernel. -/
structure ExchangeControl (V : Submodule ℝ (ι → ℝ)) (F : κ → ι → ℤ)
    (p : ℕ) (h : ι → ℤ) : Prop where
  modulus : p = 2 ∨ p = 3
  graphTU : UnitSpace (graph V F)
  two : p = 2 → ∀ q, Circuit V q → markCount F q ≤ 3 ∧
    markCount F q ≡ h ⬝ᵥ q [ZMOD 2]
  three : p = 3 → ∀ q, Circuit V q → |h ⬝ᵥ q| ≤ 3 ∧
    3 * markCount F q + |h ⬝ᵥ q| ≤ 6 ∧ h ⬝ᵥ q ≡ markCount F q [ZMOD 2]

theorem markCount_pair (hab : a ≠ b) (ha : F a ⬝ᵥ q ≠ 0) (hb : F b ⬝ᵥ q ≠ 0) :
    2 ≤ markCount F q := by
  classical
  have h₁ : 1 ≤ |F a ⬝ᵥ q| := Int.add_one_le_of_lt (abs_pos.mpr ha)
  have h₂ : 1 ≤ |F b ⬝ᵥ q| := Int.add_one_le_of_lt (abs_pos.mpr hb)
  have hs : ∑ j ∈ ({a,b} : Finset κ), |F j ⬝ᵥ q| ≤ markCount F q :=
    sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ ↦ abs_nonneg _)
  simp [hab] at hs
  omega

theorem markCount_other (hab : a ≠ b) (ha : F a ⬝ᵥ q ≠ 0) (hb : F b ⬝ᵥ q ≠ 0)
    (hm : markCount F q ≤ 2) (hja : j ≠ a) (hjb : j ≠ b) : F j ⬝ᵥ q = 0 := by
  classical
  have h₁ : 1 ≤ |F a ⬝ᵥ q| := Int.add_one_le_of_lt (abs_pos.mpr ha)
  have h₂ : 1 ≤ |F b ⬝ᵥ q| := Int.add_one_le_of_lt (abs_pos.mpr hb)
  have hs : ∑ k ∈ ({j,a,b} : Finset κ), |F k ⬝ᵥ q| ≤ markCount F q :=
    sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ ↦ abs_nonneg _)
  simp [hab, hja, hjb] at hs
  exact abs_eq_zero.mp (by have := abs_nonneg (F j ⬝ᵥ q); omega)

namespace ExchangeControl

variable (hc : ExchangeControl V F p h)

include hc

theorem neutral_bound (hq : Circuit V q) (hn : (p : ℤ) ∣ h ⬝ᵥ q) :
    markCount F q ≤ 2 := by
  rcases hc.modulus with rfl | rfl
  · obtain ⟨hm, he⟩ := hc.two rfl _ hq
    norm_num at hn
    have hd := he.dvd_iff.mpr hn
    omega
  · obtain ⟨_, hm, _⟩ := hc.three rfl _ hq
    have := abs_nonneg (h ⬝ᵥ q)
    omega

theorem neutral_single (hq : Circuit V q) (hn : (p : ℤ) ∣ h ⬝ᵥ q)
    (hm : markCount F q = 1) :
    p = 3 ∧ |h ⬝ᵥ q| = 3 := by
  rcases hc.modulus with rfl | rfl
  · norm_num at hn
    have hd := (hc.two rfl _ hq).2.dvd_iff.mpr hn
    rw [hm] at hd
    omega
  · obtain ⟨hb, _, he⟩ := hc.three rfl _ hq
    have hne : ¬ (2 : ℤ) ∣ h ⬝ᵥ q := fun h' ↦ by
      have hd := he.dvd_iff.mp h'
      rw [hm] at hd
      omega
    have ht := abs_le.mp hb
    norm_num at hn
    exact ⟨rfl, by rcases le_total 0 (h ⬝ᵥ q) with h'|h'
                   · rw [abs_of_nonneg h']; omega
                   · rw [abs_of_nonpos h']; omega⟩

theorem pair_zero (hp : p = 3) (hq : Circuit V q) (hab : a ≠ b)
    (ha : F a ⬝ᵥ q ≠ 0) (hb : F b ⬝ᵥ q ≠ 0) : h ⬝ᵥ q = 0 := by
  have hm := markCount_pair hab ha hb
  have bound := (hc.three hp q hq).2.1
  exact abs_eq_zero.mp (by have := abs_nonneg (h ⬝ᵥ q); omega)

end ExchangeControl
end GroupOptimization.TrimodularIP.Representatives
