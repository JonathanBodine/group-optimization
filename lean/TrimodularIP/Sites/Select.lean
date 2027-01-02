import TrimodularIP.Sites.Upgrade

/-! # TU mark selection (Lemma 5.5) -/

set_option autoImplicit false
noncomputable section

namespace GroupOptimization.TrimodularIP.Sites

open Circuits Representatives Matrix Finset Function
open scoped Classical

variable {ι : Type} [Fintype ι] {V : Submodule ℝ (ι → ℝ)}

namespace Selection

variable {g h q : ι → ℤ} {J T U : Finset ι} {j : ℤ}

def cubeRoot (x : ℝ) := ⌊x ^ ((1:ℝ) / 3)⌋₊

theorem cube_bounds {x : ℝ} (hx : 0 ≤ x) :
    (cubeRoot x : ℝ) ^ 3 ≤ x ∧ x < ((cubeRoot x : ℝ) + 1) ^ 3 := by
  have he : (x ^ ((1:ℝ) / 3)) ^ 3 = x := by
    rw [← Real.rpow_mul_natCast hx]
    norm_num
  constructor
  · exact (pow_le_pow_left₀ (by positivity) (Nat.floor_le (Real.rpow_nonneg hx _)) 3).trans_eq he
  · exact he.symm.trans_lt (pow_lt_pow_left₀ (Nat.lt_floor_add_one _) (Real.rpow_nonneg hx _)
      (by decide : (3:ℕ) ≠ 0))

theorem Data.select (D : Data V J g h) {ε : ℝ} (he : 0 < ε) (he' : ε ≤ 1)
    (hd : Dom V g ε J) :
    ∃ P ⊆ J, cubeRoot (ε * J.card / 90) ≤ 90 * P.card ∧ Dom V g 3 P := by
  obtain ⟨A,hA,hc,ha⟩ := domination_rounding D.unit D.unit.dual (integral_row V g) J he.le he' hd
  have hd' : Dom V g ((1:ℤ) : ℝ) A := by simpa [Dom] using ha
  obtain ⟨B,hB,hsize,hb⟩ := D.upgrade (.inl rfl) hA hd' A.card (by simp [Large])
  have hB' : Dom V g ((2:ℤ) : ℝ) B := by norm_num at hb ⊢; exact hb
  let m := cubeRoot (ε * J.card / 90)
  have hm : Large 2 m B.card := by
    have h1 := (cube_bounds (by positivity : 0 ≤ ε * J.card / 90)).1
    have h2 : (A.card : ℝ) ≤ 90 * B.card := by exact_mod_cast hsize
    have : (m : ℝ)^3 ≤ B.card := by unfold m;linarith
    simp only [Large,show (2:ℤ) ≠ 1 by decide,ite_false]
    exact_mod_cast this
  obtain ⟨P,hP,hsize',hp⟩ := D.upgrade (.inr rfl) (hB.trans hA) hB' m hm
  norm_num at hp
  exact ⟨P,hP.trans (hB.trans hA),hsize',hp⟩

/-- Integral forms on the lattice have integral ambient representatives.
Only integrality of the first row and the congruence are needed. -/
theorem represent (hv : UnitSpace V) (J : Finset ι) {u v : ι → ℝ}
    (hi : IntegralOn V u) (hc : IntegralOn V ((3:ℝ)⁻¹ • (u-v)))
    (hn : ∀ x ∈ V, 0 ≤ x → 0 ≤ u ⬝ᵥ x)
    (hr : ∀ q, Circuit V q → 0 ≤ q → ∃ r : ℤ, u ⬝ᵥ realVec q = r ∧ r % 3 ≠ 2)
    (ho : ∀ q, Circuit V q → 0 ≤ q → 0 < ∑ i ∈ J, q i → u ⬝ᵥ realVec q ≠ 1)
    (hs : ∀ q, Circuit V q → |v ⬝ᵥ realVec q| ≤ 3) :
    ∃ g h, Data V J g h ∧ ∀ x ∈ V, realVec g ⬝ᵥ x = u ⬝ᵥ x := by
  obtain ⟨g,_,hg,_,_⟩ := integralSignedMinimum hv hi (le_refl (0 : ι → ℝ))
  obtain ⟨k,_,hk,_,_⟩ := integralSignedMinimum hv hc (le_refl (0 : ι → ℝ))
  let h := g - (3:ℤ) • k
  have hh (q : ι → ℤ) : h ⬝ᵥ q = g ⬝ᵥ q - 3 * (k ⬝ᵥ q) := by
    rw [sub_dotProduct,smul_dotProduct,smul_eq_mul]
  refine ⟨g,h,⟨hv,fun x hx hp ↦ by rw [hg x hx];exact hn x hx hp,?_,?_,?_,?_⟩,hg⟩
  · intro q hq hp
    obtain ⟨r,he,hr⟩ := hr q hq hp
    have := (hg _ hq.elementary.mem).trans he
    rw [realVec_dot,Int.cast_inj] at this
    rwa [this]
  · intro q hq hp hpos he
    apply ho q hq hp hpos
    rw [← hg _ hq.elementary.mem,realVec_dot,he,Int.cast_one]
  · intro q _
    rw [hh,sub_sub_cancel]
    exact dvd_mul_right _ _
  · intro q hq
    have e := hk _ hq.elementary.mem
    rw [smul_dotProduct,smul_eq_mul,sub_dotProduct,← hg _ hq.elementary.mem,
      realVec_dot,realVec_dot] at e
    have e' : ((h ⬝ᵥ q : ℤ) : ℝ) = v ⬝ᵥ realVec q := by
      rw [hh]
      push_cast
      linarith
    exact_mod_cast (e'.symm ▸ hs q hq : |((h ⬝ᵥ q : ℤ) : ℝ)| ≤ 3)

end Selection

open Selection

/-- **Lemma 5.5**. The row difference divided by three is integral on
the lattice, the intrinsic congruence hypothesis of the manuscript.
The two size conclusions are multiplied by 90 to avoid rational casts. -/
theorem tu_select (hv : UnitSpace V) (J : Finset ι) {g h : ι → ℝ}
    (hi : IntegralOn V g) (hc : IntegralOn V ((3:ℝ)⁻¹ • (g-h)))
    (hn : ∀ x ∈ V, 0 ≤ x → 0 ≤ g ⬝ᵥ x)
    (hr : ∀ q, Circuit V q → 0 ≤ q → ∃ r : ℤ, g ⬝ᵥ realVec q = r ∧ r % 3 ≠ 2)
    (ho : ∀ q, Circuit V q → 0 ≤ q → 0 < ∑ i ∈ J, q i → g ⬝ᵥ realVec q ≠ 1)
    (hs : ∀ q, Circuit V q → |h ⬝ᵥ realVec q| ≤ 3) :
    (∀ (j : ℤ), j = 1 ∨ j = 2 → ∀ T ⊆ J,
      (∀ x ∈ V, 0 ≤ x → (j : ℝ) * ∑ i ∈ T, x i ≤ g ⬝ᵥ x) →
      ∃ P ⊆ T, (if j = 1 then T.card else cubeRoot T.card) ≤ 90 * P.card ∧
        ∀ x ∈ V, 0 ≤ x → ((j : ℝ) + 1) * ∑ i ∈ P, x i ≤ g ⬝ᵥ x) ∧
    (∀ ε : ℝ, 0 < ε → ε ≤ 1 → (∀ x ∈ V, 0 ≤ x → ε * ∑ i ∈ J, x i ≤ g ⬝ᵥ x) →
      ∃ P ⊆ J, cubeRoot (ε * J.card / 90) ≤ 90 * P.card ∧
        ∀ x ∈ V, 0 ≤ x → 3 * ∑ i ∈ P, x i ≤ g ⬝ᵥ x) := by
  obtain ⟨a,b,D,he⟩ := represent hv J hi hc hn hr ho hs
  constructor
  · intro j hj T ht hd
    have hm : Large j (if j = 1 then T.card else cubeRoot T.card) T.card := by
      unfold Large
      split
      · exact le_rfl
      · exact_mod_cast (cube_bounds (Nat.cast_nonneg (α := ℝ) T.card)).1
    obtain ⟨P,hP,hsize,hdom⟩ := D.upgrade hj ht
      (fun x hx hp ↦ by rw [he x hx];exact hd x hx hp) _ hm
    exact ⟨P,hP,hsize,fun x hx hp ↦ (hdom x hx hp).trans_eq (he x hx)⟩
  · intro ε hp hu hd
    obtain ⟨P,hP,hsize,hdom⟩ := D.select hp hu
      (fun x hx h ↦ by rw [he x hx]; exact hd x hx h)
    exact ⟨P,hP,hsize,fun x hx h ↦ (hdom x hx h).trans_eq (he x hx)⟩

end GroupOptimization.TrimodularIP.Sites
