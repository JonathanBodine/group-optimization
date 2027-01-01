import GeneralDeltaIP.AstraPricing.Bound

/-! # The digit and membership tests characterize tightness at a minimum intercept -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Astra.Pricing

open Matrix Polyhedra IP GroupConstrainedIP GroupSFM GroupSFM.Machine
open scoped Classical

open Finset

namespace Job

variable {k : ℕ} {J : Job k} {X : J.Family} {m : ℕ} {A : Quote k} {x : J.Point}
variable {test : J.Point → Bool}

theorem zero_iff : A.value = 0 ↔ A.z = 0 := by
  have pos : (0:ℚ) < A.d := by exact_mod_cast A.pos
  simp [Quote.value,div_eq_iff pos.ne']

theorem read_iff : A.value = J.profit x ↔ A.z = J.profit x * A.d := by
  have pos : (0:ℚ) < A.d := by exact_mod_cast A.pos
  rw [Quote.value,div_eq_iff pos.ne']
  norm_cast

theorem success (h : J.inside X) (c : J.certificate X m A.value A.vec)
    (ht : ∀ x ∈ X, test x = true) : J.stop test A ∧ J.solves X (J.result A) := by
  rcases c with ⟨b,p|⟨x,e,g⟩⟩
  · have a := zero_iff.mp p
    refine ⟨.inl a,?_⟩
    rw [result,ite_eq_left a]
    rintro ⟨y,hy⟩
    have v := support_exact b hy
    rw [p] at v
    exact (positive (h _ hy.1)).not_ge (by exact_mod_cast v)
  have d : J.decode A = x := recover (h _ e.1) g
  have ne : A.z ≠ 0 := by
    intro z
    have t : (J.profit x : ℚ) = 0 := g.symm.trans (zero_iff.mpr z)
    exact (positive (h _ e.1)).ne' (by exact_mod_cast t)
  refine ⟨.inr ?_,?_⟩
  · rw [valid,d]
    exact ⟨⟨e.2,read_iff.mp g⟩,ht _ e.1⟩
  rw [result,ite_eq_right ne,d]
  refine ⟨e,fun y hy ↦ compare (h _ hy.1) (h _ e.1) ?_⟩
  exact_mod_cast (support_exact b hy).trans_eq g

theorem failed (b : J.bound X m A.value A.vec) (c : ¬J.admits X m)
    (ht : ∀ x, test x = true → x ∈ X) : ¬J.stop test A := by
  rintro (z|⟨⟨e,f⟩,t⟩)
  · exact c ⟨_,_,b,.inl (zero_iff.mpr z)⟩
  exact c ⟨_,_,b,.inr ⟨_,⟨ht _ t,e⟩,read_iff.mpr f⟩⟩

theorem unit (J : Job k) (X : J.Family) : J.filter X 1 = X := by
  ext
  simp [filter,eligible]

theorem all_prices (h : ∀ c : J.Point, J.mixture X (c ⬝ᵥ ·)) :
    J.mixture (J.filter X 1) J.profit := by
  rw [unit]
  intro ι _ x hx w hw hs ht
  obtain ⟨y,e,t⟩ := h J.c x hx w hw hs ht
  refine ⟨y,e,?_⟩
  simp only [affine,Int.cast_add,mul_add,sum_add_distrib,← sum_mul,hs,one_mul]
  exact add_le_add le_rfl t

end Job

end GroupOptimization.GeneralDeltaIP.Astra.Pricing
