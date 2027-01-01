import GeneralDeltaIP.Paper6.CompactInterval

/-! # A bounded collection of sign tests preserves exchange certificates

We only need to know that a common integral dilation of the prices
permits new step charges. Fourier–Motzkin elimination witnesses this
using tests of polynomial size in fixed dimension. No rows of the
potentially exponential inequality system are enumerated. -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Paper.S6.Compact

open Matrix Polyhedra Finset FlowPrivate ResiduePatterns
open scoped Classical

variable {I : Type} {k n m : ℕ}

def grow (m : ℕ) := m + 2*m*m

def bound : ℕ → ℕ → ℕ
  | 0,m => m
  | n+1,m => bound n (grow m)

def dilation : ℕ → ℕ → ℕ
  | 0,_ => 1
  | n+1,m => m.factorial * dilation n (grow m)

theorem dilation_pos (n m) : 0 < dilation n m := by
  induction n generalizing m with
  | zero => exact Nat.one_pos
  | succ n ih => exact Nat.mul_pos (Nat.factorial_pos _) (ih _)

theorem bound_ge (n m) : m ≤ bound n m := by
  induction n generalizing m with
  | zero => exact le_rfl
  | succ n ih => exact (Nat.le_add_right _ _).trans (ih (grow m))

def drop (a : I → ℤ) (U : I → Fin k → ℤ) : I ⊕ (I × I) → Fin k → ℤ
  | .inl i => if a i = 0 then U i else 0
  | .inr (i,j) => if 0 < a i ∧ a j < 0 then -a j • U i + a i • U j else 0

theorem small_drop {a : I → ℤ} {U : I → Fin k → ℤ} (ha : ∀ i, |a i| ≤ m)
    (hu : ∀ i j, |U i j| ≤ m) (e v) : |drop a U e v| ≤ grow m := by
  rcases e with i | ⟨i,j⟩
  · simp only [drop]
    split
    · exact (hu i v).trans (by unfold grow; norm_cast; omega)
    simp
  simp only [drop]
  split
  swap
  · simp
  rw [Pi.add_apply,Pi.smul_apply,Pi.smul_apply,smul_eq_mul,smul_eq_mul]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_neg,abs_mul]
  have x := mul_le_mul (ha j) (hu i v) (abs_nonneg _) (Nat.cast_nonneg _)
  have y := mul_le_mul (ha i) (hu j v) (abs_nonneg _) (Nat.cast_nonneg _)
  unfold grow
  push_cast
  nlinarith

theorem drop_iff (a : I → ℤ) (U : I → Fin n → ℤ) (V : I → Fin k → ℤ)
    (x : Fin n → ℤ) (w : Fin k → ℤ) (z : ℤ) :
    (∀ i, drop a U i ⬝ᵥ x ≤ z * (drop a V i ⬝ᵥ w)) ↔
      compatible a (fun i ↦ z * (V i ⬝ᵥ w) - U i ⬝ᵥ x) := by
  have eq (i j) (h : 0 < a i ∧ a j < 0) :
      (drop a U (.inr (i,j)) ⬝ᵥ x ≤ z * (drop a V (.inr (i,j)) ⬝ᵥ w)) ↔
      0 ≤ -a j * (z * (V i ⬝ᵥ w) - U i ⬝ᵥ x) +
        a i * (z * (V j ⬝ᵥ w) - U j ⬝ᵥ x) := by
    simp only [drop,ite_eq_left h,add_dotProduct,smul_dotProduct,smul_eq_mul]
    constructor <;> intro t <;> linarith
  constructor
  · intro h
    refine ⟨fun i hi ↦ ?_,fun i j p q ↦ (eq i j ⟨p,q⟩).mp (h _)⟩
    simpa [drop,hi,sub_nonneg] using h (.inl i)
  rintro h (i|⟨i,j⟩)
  · by_cases hi : a i = 0
    · simpa [drop,hi,sub_nonneg] using h.1 i hi
    simp [drop,hi]
  by_cases e : 0 < a i ∧ a j < 0
  · exact (eq i j e).mpr (h.2 i j e.1 e.2)
  simp [drop,e]

def Preserves (w v : Fin k → ℤ) (r : ℕ) :=
  ∀ b : Fin k → ℤ, (∀ i, |b i| ≤ r) → (0 ≤ b ⬝ᵥ v ↔ 0 ≤ b ⬝ᵥ w)

theorem preserve [Fintype I] (U : I → Fin n → ℤ) (V : I → Fin k → ℤ)
    (hu : ∀ i j, |U i j| ≤ m) (hv : ∀ i j, |V i j| ≤ m)
    (w v : Fin k → ℤ) (tests : Preserves w v (bound n m))
    (x : Fin n → ℤ) (z : ℤ) (pos : 0 < z)
    (ok : ∀ i, U i ⬝ᵥ x ≤ z * (V i ⬝ᵥ w)) :
    ∃ y : Fin n → ℤ, ∀ i, U i ⬝ᵥ y ≤ dilation n m * (V i ⬝ᵥ v) := by
  induction n generalizing m I with
  | zero =>
    refine ⟨0,fun i ↦ ?_⟩
    have h := ok i
    rw [dotProduct,Fintype.sum_empty,mul_nonneg_iff_of_pos_left pos] at h
    rw [dotProduct_zero,dilation,Nat.cast_one,one_mul]
    exact (tests _ (hv i)).mpr h
  | succ n ih =>
    let a := fun i ↦ vecHead (U i)
    let A := fun i ↦ vecTail (U i)
    have head (i) : |a i| ≤ m := hu i _
    have tail (i j) : |A i j| ≤ m := hu i _
    have compat : compatible a (fun i ↦ z*(V i ⬝ᵥ w) - A i ⬝ᵥ vecTail x) := by
      apply compatible_of _ _ (vecHead x)
      intro i
      rw [le_sub_iff_add_le]
      have t := ok i
      rw [show x = vecCons (vecHead x) (vecTail x) by
            ext k; cases k using Fin.cases <;> rfl,
        dotProduct_cons] at t
      exact t
    obtain ⟨y,hy⟩ := ih (drop a A) (drop a V) (small_drop head tail) (small_drop head hv)
      tests (vecTail x) ((drop_iff _ _ _ _ _ _).mpr compat)
    obtain ⟨u,ok'⟩ := restore ((drop_iff _ _ _ _ _ _).mp hy) head
    let f : ℤ := m.factorial
    refine ⟨vecCons u (f • y),fun i ↦ ?_⟩
    rw [dotProduct_cons,dotProduct_smul,smul_eq_mul,dilation,Nat.cast_mul]
    have r : a i * u ≤ f * (dilation n (grow m) * (V i ⬝ᵥ v) - A i ⬝ᵥ y) := ok' i
    change a i*u + f*(A i ⬝ᵥ y) ≤ f*dilation n (grow m)*(V i ⬝ᵥ v)
    linarith

end GroupOptimization.GeneralDeltaIP.Paper.S6.Compact
