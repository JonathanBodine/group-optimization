import GeneralDeltaChallenges.SquareTestFaces
import GeneralDeltaIP.FlagDual.Results

/-! # Dual presentations for lifted boundary readings -/

namespace GroupOptimization.GeneralDeltaIP.SquareTest

open Binary Relations Readout Finset
open scoped Classical

variable {E I J : Type} [Fintype E] [Fintype I] [Fintype J]

private theorem spreadDot (l : I → E) (x : Bits E) (b : Bits I) :
    x ⬝ᵥ spread l b = b ⬝ᵥ (x ∘ l) := by
  simp only [dotProduct, spread, mul_sum, mul_ite, mul_zero]
  rw [sum_comm]
  simp [mul_comm]

private theorem liftDot (l : I → E) (P : J → Bits I) (x : Bits E) (z : Bits (J ⊕ E)) :
    liftRows l P x ⬝ᵥ z =
      x ⬝ᵥ (z ∘ Sum.inr + spread l (transpose P (z ∘ Sum.inl))) := by
  rw [dotProduct_add, spreadDot, add_comm]
  unfold dotProduct
  rw [Fintype.sum_sum_type]
  congr 1
  simp only [liftRows, Sum.elim_inl, transpose, Function.comp_apply, dotProduct, sum_mul]
  conv => rhs; rw [sum_comm]
  exact sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦ by ac_rfl

theorem duality : Duality := by
  rintro E I J X Y _ _ _ l P f g U hf hg k ⟨V, hv, bound⟩
  refine ⟨dual V, ?_, by rwa [Flag.dual_eq]⟩
  intro z
  constructor
  · intro hz
    have mem : z ∘ Sum.inr + spread l (transpose P (z ∘ Sum.inl)) ∈ dual U := by
      apply mem_dual.mpr
      intro x hx
      obtain ⟨a, rfl⟩ := (hf x).mp hx
      rw [← liftDot]
      exact hz _ ((hv _).mpr ⟨a, rfl⟩)
    obtain ⟨y, hy⟩ := (hg _).mp mem
    refine ⟨(z ∘ Sum.inl, y), ?_⟩
    funext e
    cases e with
    | inl j => rfl
    | inr i =>
      simp [liftDual, hy, add_assoc, CharTwo.add_self_eq_zero]
  · rintro ⟨⟨a,y⟩,rfl⟩ x hx
    obtain ⟨b,rfl⟩ := (hv x).mp hx
    change liftRows l P (f b) ⬝ᵥ liftDual l P a (g y) = 0
    rw [liftDot]
    change f b ⬝ᵥ (g y + spread l (transpose P a) + spread l (transpose P a)) = 0
    have cancel (v : Bits E) : v + v = 0 := funext fun _ ↦ CharTwo.add_self_eq_zero _
    rw [add_assoc, cancel, add_zero]
    exact (hg (g y)).mpr ⟨y, rfl⟩ _ ((hf _).mpr ⟨b,rfl⟩)

end GroupOptimization.GeneralDeltaIP.SquareTest
