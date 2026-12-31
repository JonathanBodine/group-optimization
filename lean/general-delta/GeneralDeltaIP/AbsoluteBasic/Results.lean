import GeneralDeltaIP.AbsoluteBasic.Step

/-! # An independent support at no greater weighted absolute cost

Fix the signs of the input and work with nonnegative coordinates.
Among lifts costing no more, choose one of minimum support. A supported
kernel direction would contradict minimality by the first-zero step.
-/

noncomputable section
namespace GroupOptimization.GeneralDeltaIP.Gain

open Matrix Finset

namespace AbsoluteBasic

variable {J : Type} {N : ℕ}

/-- A support-minimal nonnegative lift is basic even with zero prices. -/
theorem nonnegative (A : Matrix J (Fin N) ℝ) (x c : Fin N → ℝ)
    (hx : ∀ i, 0 ≤ x i) (hc : ∀ i, 0 ≤ c i) :
    ∃ y : Fin N → ℝ, (∀ i, 0 ≤ y i) ∧ nz y ⊆ nz x ∧
      A *ᵥ y = A *ᵥ x ∧ c ⬝ᵥ y ≤ c ⬝ᵥ x ∧
      ∀ w : Fin N → ℝ, (∀ i, y i = 0 → w i = 0) → A *ᵥ w = 0 → w = 0 := by
  classical
  let P (k : ℕ) := ∃ y : Fin N → ℝ, (∀ i, 0 ≤ y i) ∧ nz y ⊆ nz x ∧
    A *ᵥ y = A *ᵥ x ∧ c ⬝ᵥ y ≤ c ⬝ᵥ x ∧ (nz y).card = k
  have ex : ∃ k, P k := ⟨_,x,hx,Subset.rfl,rfl,le_rfl,rfl⟩
  obtain ⟨y,hy,hs,he,hle,hm⟩ := Nat.find_spec ex
  refine ⟨y,hy,hs,he,hle,fun w hw hk ↦ ?_⟩
  by_contra hn
  obtain ⟨z,hz,hze,hzl,hsub⟩ := reduce hy hc hw hk hn
  exact (card_lt_card hsub).not_ge (hm.trans_le (Nat.find_min' ex
    (show P (nz z).card from ⟨z,hz,hsub.1.trans hs,hze.trans he,hzl.trans hle,rfl⟩)))

def flip (x y : Fin N → ℝ) : Fin N → ℝ := fun i ↦ if x i < 0 then -y i else y i

def signed (A : Matrix J (Fin N) ℝ) (x : Fin N → ℝ) : Matrix J (Fin N) ℝ :=
  Matrix.of fun j ↦ flip x (A j)

theorem flip_twice (x y : Fin N → ℝ) : flip x (flip x y) = y := by
  funext i
  unfold flip
  split <;> simp

theorem flip_abs (x : Fin N → ℝ) : flip x (fun i ↦ |x i|) = x := by
  funext i
  simp only [flip]
  split
  · rw [abs_of_neg ‹_›,neg_neg]
  exact abs_of_nonneg (not_lt.mp ‹_›)

theorem signed_mul (A : Matrix J (Fin N) ℝ) (x y : Fin N → ℝ) :
    signed A x *ᵥ y = A *ᵥ flip x y := by
  funext j
  simp only [Matrix.mulVec,dotProduct]
  refine sum_congr rfl fun i _ ↦ ?_
  simp only [signed,of_apply,flip]
  split <;> simp

end AbsoluteBasic

open AbsoluteBasic (nonnegative signed signed_mul flip_abs flip_twice mem_nz)

/-- Preserve the real right side and the original orthant while removing
all dependencies among the columns in the support. -/
theorem abs_basic {J : Type} {N : ℕ} (A : Matrix J (Fin N) ℤ) (x c : Fin N → ℝ)
    (hc : ∀ i, 0 ≤ c i) :
    ∃ y : Fin N → ℝ, realMatrix A *ᵥ y = realMatrix A *ᵥ x ∧
      (∀ i, (0 ≤ x i → 0 ≤ y i) ∧ (x i ≤ 0 → y i ≤ 0)) ∧
      (∑ i, c i * |y i|) ≤ (∑ i, c i * |x i|) ∧
      ∀ w : Fin N → ℝ, (∀ i, y i = 0 → w i = 0) → realMatrix A *ᵥ w = 0 → w = 0 := by
  obtain ⟨y,hy,hs,he,hle,hind⟩ := nonnegative (signed (realMatrix A) x)
    (fun i ↦ |x i|) c (fun i ↦ abs_nonneg _) hc
  rw [signed_mul,signed_mul,flip_abs] at he
  refine ⟨AbsoluteBasic.flip x y,he,?_,?_,?_⟩
  · intro i
    rcases lt_trichotomy (x i) 0 with neg|zero|pos
    · simp [AbsoluteBasic.flip,neg,neg.not_ge,hy i]
    · have hz : y i = 0 := by
        by_contra hn
        exact (mem_nz.mp (hs (mem_nz.mpr hn))) (by simp [zero])
      simp [AbsoluteBasic.flip,hz]
    simp [AbsoluteBasic.flip,pos.not_ge,pos.not_gt,hy i]
  · have eq (i) : |AbsoluteBasic.flip x y i| = y i := by
      unfold AbsoluteBasic.flip
      split <;> simp [abs_of_nonneg (hy i)]
    simp only [eq]
    exact hle
  intro w hw hk
  have hz : AbsoluteBasic.flip x w = 0 := by
    refine hind _ (fun i hi ↦ ?_) ?_
    · have z := hw i (by simp [AbsoluteBasic.flip,hi])
      simp [AbsoluteBasic.flip,z]
    rw [signed_mul,flip_twice,hk]
  rw [← flip_twice x w,hz]
  funext i
  simp [AbsoluteBasic.flip]

end GroupOptimization.GeneralDeltaIP.Gain
