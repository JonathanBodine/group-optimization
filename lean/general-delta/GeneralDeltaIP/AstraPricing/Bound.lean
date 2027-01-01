import GeneralDeltaIP.AstraPricing.Radix
import GeneralDeltaIP.DualPrice.Basic

/-! # A certificate at the promised modulus via finite pricing duality -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Astra.Pricing

open Matrix Polyhedra IP GroupConstrainedIP GroupSFM GroupSFM.Machine
open scoped Classical

open Finset

namespace Job

variable {k : ℕ} {J : Job k} {X : J.Family} {m : ℕ} {A : Quote k} {x : J.Point}

theorem exact_mem (h : J.exact X x) (m : ℕ) : x ∈ J.filter X m :=
  mem_filter.mpr ⟨h.1,fun i ↦ by simp [residual,h.2]⟩

theorem support_exact {z : ℚ} {w : Vec ℚ k} (h : J.bound X m z w)
    (e : J.exact X x) : (J.profit x : ℚ) ≤ z := by
  simpa [residual,e.2,intVec,dotProduct] using h.2 x (exact_mem e m)

theorem dual (h : J.inside X) (b : J.mixture (J.filter X m) J.profit) :
    J.admits X m := by
  have aux : ∃ z : ℤ, 0 ≤ z ∧ (z = 0 ∨ ∃ x, J.exact X x ∧ z = J.profit x) ∧
      ∀ x, J.exact X x → J.profit x ≤ z := by
    by_cases e : ∃ y, J.exact X y
    · obtain ⟨y,hy⟩ := e
      obtain ⟨v,hv,l⟩ := (X.filter (J.exact X)).exists_max_image J.profit
        ⟨y,mem_filter.mpr ⟨hy.1,hy⟩⟩
      exact ⟨J.profit v,(positive (h _ (mem_filter.mp hv).1)).le,
        .inr ⟨_,(mem_filter.mp hv).2,rfl⟩,fun x hx ↦ l x (mem_filter.mpr ⟨hx.1,hx⟩)⟩
    exact ⟨0,le_rfl,.inl rfl,fun x hx ↦ (e ⟨x,hx⟩).elim⟩
  obtain ⟨z,hz,s,t⟩ := aux
  let x : ↥(J.filter X m) → J.Point := Subtype.val
  have g : ∃ w : Vec ℚ k, ∀ i, ((-z:ℤ):ℚ) +
      ∑ j, w j * (((J.F *ᵥ x i) j:ℚ) - J.t j) ≤ ((-J.profit (x i):ℤ):ℚ) := by
    apply (Gain.dualPrice (fun i ↦ J.F *ᵥ x i) (fun i ↦ -J.profit (x i)) J.t (-z)).mp
    intro w hw hs ht
    obtain ⟨y,⟨hy,he⟩,p⟩ := b x (fun i ↦ i.2) w hw hs ht
    have c := t y ⟨(mem_filter.mp hy).1,he⟩
    simp only [Int.cast_neg,mul_neg,Finset.sum_neg_distrib,neg_le_neg_iff]
    exact p.trans (by exact_mod_cast c)
  obtain ⟨w,hw⟩ := g
  refine ⟨z,-w,⟨by exact_mod_cast hz,fun y hy ↦ ?_⟩,?_⟩
  · have r := hw ⟨y,hy⟩
    change ((-z : ℤ) : ℚ) + ∑ j, w j * (((J.F *ᵥ y) j : ℚ) - J.t j) ≤
      ((-J.profit y : ℤ) : ℚ) at r
    rw [dotProduct_comm]
    simp only [intVec,residual,dotProduct,Pi.neg_apply,Pi.sub_apply,Int.cast_neg,Int.cast_sub,
      neg_mul,Finset.sum_neg_distrib] at r ⊢
    linarith
  rcases s with s|⟨y,e,v⟩
  · exact Or.inl (by simp [s])
  exact Or.inr ⟨y,e,by rw [v]⟩

end Job

end GroupOptimization.GeneralDeltaIP.Astra.Pricing
