import GeneralDeltaIP.AstraPacking.TraceTU

/-! # The common representative and every other trace lift -/
noncomputable section
namespace GroupOptimization.GeneralDeltaIP.AstraPacking.Joins
open Matrix Finset StarRefinement LaminarTrees Paper.S2.Assembly
open scoped Classical

variable {E I J : Type} [Fintype E] [Fintype I] [Fintype J]
  {n : ℕ} {o : Output} {s : Finset (Index o)}
variable {T : J → Triple E}

namespace Triple

theorem changed_mul (sep : Separate T) (M : Matrix I E ℤ) (y : E → ℤ) :
    changed T M *ᵥ y = M *ᵥ lift T y := by
  funext i
  simp only [mulVec,dotProduct,changed,of_apply]
  conv_rhs => rw [← Equiv.sum_comp (turn sep)]
  apply sum_congr rfl
  intro e _
  have h : (slot T (slot T e).1).1 = e := (turn sep).left_inv e
  change _ = M i (slot T e).1 * lift T y (slot T e).1
  rw [lift,h,mul_assoc]

omit [Fintype J] in
theorem zero {x y : E → ℤ} (a : Copies T x y) : chi T *ᵥ y = 0 := by
  funext j
  change (∑ e, chi T j e * y e) = 0
  rw [chi_sum]
  have := a.1 j
  unfold cycle at this
  omega

omit [Fintype E] in
theorem shifts (sep : Separate T) {x y : E → ℤ} (a : Copies T x y) :
    x - lift T y = ∑ j, x (T j).a • chi T j := by
  funext e
  rw [Pi.sub_apply,Finset.sum_apply]
  by_cases he : ∃ j, (T j).has e
  · obtain ⟨j,h⟩ := he
    rw [sum_eq_single j]
    · simp only [Pi.smul_apply,smul_eq_mul,chi,of_apply,ite_eq_left h,mul_one]
      have := a.1 j
      unfold cycle at this
      obtain ⟨u,v,w⟩ := values sep j y
      rcases h with rfl|rfl|rfl <;> omega
    · intro i _ ne
      have m : ¬ (T i).has e := fun z ↦ ne (sep e i j z h)
      simp [chi,m]
    simp
  have k := not_exists.mp he
  simp [a.2 e k,chi,k,lift,off e k]

theorem replace (sep : Separate T) {x y : E → ℤ} (a : Copies T x y)
    (u : E → ℤ) (ann : ∀ j, u ⬝ᵥ chi T j = 0) :
    u ⬝ᵥ lift T y = u ⬝ᵥ x := by
  have h := congrArg (fun v ↦ u ⬝ᵥ v) (shifts sep a)
  simp only [dotProduct_sub,dotProduct_sum,dotProduct_smul,ann,smul_zero,sum_const_zero] at h
  exact (sub_eq_zero.mp h).symm

end Triple
end GroupOptimization.GeneralDeltaIP.AstraPacking.Joins