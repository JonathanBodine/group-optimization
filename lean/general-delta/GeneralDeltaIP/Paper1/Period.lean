import GeneralDeltaChallenges.Paper1Modulus
import GeneralDeltaIP.Paper1.Search
import GeneralDeltaIP.Paper7.Interpolation
import GeneralDeltaIP.DualPrice.Basic
import GeneralDeltaIP.RegularPricing.Modulus

/-! # Existence of a successful modulus, including empty slices -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Paper.S1.Slice

open Matrix Finset GroupSFM GroupSFM.Machine GroupConstrainedIP
open scoped Classical

variable {I : Slice} {m M : ℕ} {xs : List I.Point} {qs : List I.Query} {p : I.Quote}

theorem peak (I : Slice) : ∃ z : ℤ, (∃ y, I.tight z y) ∧
    (∀ x, I.exact x → I.profit x ≤ z) := by
  let S := (Finset.Icc 0 I.u).filter I.exact
  have mem (y) : y ∈ S ↔ I.exact y :=
    mem_filter.trans (and_iff_right_of_imp fun h ↦ mem_Icc.mpr h.1.1)
  by_cases h : ∃ y, I.exact y
  · obtain ⟨x,hx⟩ := h
    obtain ⟨y,hy,hm⟩ := exists_max_image S I.profit ⟨x,(mem x).mpr hx⟩
    have b : ∀ w, I.exact w → I.profit w ≤ I.profit y := fun w hw ↦ hm w ((mem w).mpr hw)
    exact ⟨_,⟨some y,(mem y).mp hy,rfl,b⟩,b⟩
  exact ⟨0,⟨none,by simp,h⟩,fun x hx ↦ (h ⟨x,hx⟩).elim⟩

theorem exact_only (h : ∀ y, I.Xm m y → I.J.W *ᵥ y = I.J.t) : I.admits m := by
  obtain ⟨z,hz,b⟩ := peak I
  refine ⟨Fin.cons (z : ℚ) (0 : Fin I.J.r → ℚ),fun y hy ↦ ?_,by simpa using hz⟩
  have he : I.exact y := ⟨hy.1,h y hy⟩
  rw [exact_price he,Fin.cons_zero]
  exact_mod_cast b y he

theorem by_period (hi : S7.PricedAt I.J.T I.J.W I.J.L.γ m)
    (hu : 0 ≤ I.u) : I.admits m := by
  let Ω := {y // I.Xm m y}
  let en : Ω → ↥(Finset.Icc 0 I.u) := fun y ↦ ⟨y.1,mem_Icc.mpr y.2.1.1⟩
  let _ := Fintype.ofInjective en (fun a b e ↦ Subtype.ext (congrArg (fun j : ↥(Finset.Icc 0 I.u) ↦ j.val) e))
  let x : Ω → I.Point := Subtype.val
  obtain ⟨z,hz,b⟩ := peak I
  let v := fun i ↦ I.J.W *ᵥ x i
  let c : I.Point := -I.c
  have bound : ∃ l : Fin I.J.r → ℚ, ∀ i : Ω,
      ((I.b - z : ℤ) : ℚ) + ∑ j, l j * ((v i j : ℚ) - I.J.t j) ≤ (c ⬝ᵥ x i : ℤ) := by
    apply (Gain.dualPrice v (fun i ↦ c ⬝ᵥ x i) I.J.t (I.b-z)).mp
    intro w hw hs ht
    obtain ⟨y,hy,he,hg,ht',hle⟩ := hi 0 I.u I.J.f I.J.t I.J.L.r
      (fun j ↦ (c j : ℝ)) x w hu
      (fun i ↦ ⟨i.2.1.1,i.2.1.2.1,i.2.1.2.2,i.2.2⟩) hw hs ht
    have cast (x : I.Point) : ((c ⬝ᵥ x : ℤ) : ℝ) =
        (fun j ↦ (c j : ℝ)) ⬝ᵥ (fun j ↦ (x j : ℝ)) := by simp [dotProduct]
    simp only [← cast] at hle
    refine le_trans ?_ hle
    have ble := b y ⟨⟨hy,he,hg⟩,ht'⟩
    have he' : I.b - z ≤ c ⬝ᵥ y := by rw [show c = -I.c from rfl, neg_dotProduct]; unfold profit at ble; omega
    exact_mod_cast he'
  obtain ⟨q,hq⟩ := bound
  refine ⟨Fin.cons (z : ℚ) (-q),?_,by simpa using hz⟩
  intro y hy
  have h := hq ⟨y,hy⟩
  change ((I.b - z : ℤ) : ℚ) + ∑ j, q j * (((I.J.W *ᵥ y) j : ℚ) - I.J.t j) ≤
    ((-I.c ⬝ᵥ y : ℤ) : ℚ) at h
  simp only [neg_dotProduct,Int.cast_neg,Int.cast_sub] at h
  simp only [affine,profit,Fin.cons_zero,Fin.cons_succ,Pi.neg_apply,dev,Pi.sub_apply,
    Int.cast_sub,Int.cast_add,neg_mul,Finset.sum_neg_distrib]
  linarith


theorem bounded_period {R g B : ℕ} (hr : I.J.r ≤ R) (hg : I.J.L.m ≤ g) (hb : 0 < B)
    (hs : Gain.Splits I.J.T I.J.W B) (hu : 0 ≤ I.u) :
    ∃ k, 1 ≤ k ∧ k ≤ ceiling R g B ∧ I.admits k := by
  by_cases h : 0 < I.J.r
  · have card := I.J.order_eq.trans_le hg
    refine ⟨_,?_,?_,by_period (S7.priced _ _ _ h card hb hs) hu⟩
    · have g0 := Fintype.card_pos.trans_le card
      exact Nat.mul_pos (Nat.mul_pos (by decide) (Nat.succ_pos _))
        (Nat.mul_pos (Nat.mul_pos g0 hb) (Nat.factorial_pos _))
    · exact (le_sup (f := fun r ↦ S7.period r g B) (mem_range.mpr (Nat.lt_succ_of_le hr))).trans
        (Nat.le_succ _)
  exact ⟨1,le_rfl,Nat.succ_le_succ (Nat.zero_le _),
    exact_only fun y _ ↦ funext fun j ↦ (h (Nat.zero_lt_of_lt j.isLt)).elim⟩

end GroupOptimization.GeneralDeltaIP.Paper.S1.Slice
