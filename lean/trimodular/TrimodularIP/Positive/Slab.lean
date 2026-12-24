import TrimodularIP.Positive.Batch
import TrimodularIP.Algorithm.Thirds

/-!
# Physical readings of the original slab and their tangent map

The map has one row for every original index. An inactive index
contributes zero. This padding retains the labels of old zeros.
-/

noncomputable section

namespace GroupOptimization.TrimodularIP.Positive

open Circuits Matrix Sites Representatives Marked Negative Finset Function
open scoped Classical

variable {ι κ τ : Type} {n : ℕ} {D : Matrix ι (Fin n) ℤ} {F : Matrix κ (Fin n) ℝ}
  {γ : Fin n → ℤ} {v y z : Fin n → ℝ} {j : κ} {L : (Fin n → ℝ) →ₗ[ℝ] ℝ}

def offset (i : ι ⊕ κ) : ℝ := i.elim (fun _ ↦ 0) (fun _ ↦ 1/3)

def read (D : Matrix ι (Fin n) ℤ) (F : Matrix κ (Fin n) ℝ)
    (v : Fin n → ℝ) (i : ι ⊕ κ) : ℝ := offset i + (stacked D F *ᵥ v) i

@[simp] theorem read_old (i : ι) : read D F v (.inl i) = (realMat D *ᵥ v) i :=
  zero_add _

@[simp] theorem read_loose (i : κ) : read D F v (.inr i) = 1/3 + (F *ᵥ v) i := rfl

theorem read_add (i : ι ⊕ κ) :
    read D F (v+y) i = read D F v i + (stacked D F *ᵥ y) i := by
  simp [read,mulVec_add,add_assoc]

theorem read_sub (i : ι ⊕ κ) :
    read D F (v-y) i = read D F v i - (stacked D F *ᵥ y) i := by
  simp [read,mulVec_sub,add_sub_assoc]

theorem slab : InQ3 D F v ↔ ∀ i, 0 ≤ read D F v i ∧ read D F v i ≤ 1 := by
  constructor
  · rintro ⟨h1,h2⟩ (i|j)
    · simpa using h1 i
    rw [read_loose]; constructor <;> linarith [h2 j]
  · intro h
    refine ⟨fun i ↦ by simpa using h (.inl i), fun j ↦ ?_⟩
    have hh := h (.inr j)
    rw [read_loose] at hh
    constructor <;> linarith

def inward (a : ℝ) : ℝ := if a = 0 then 1 else if a = 1 then -1 else 0

def T (D : Matrix ι (Fin n) ℤ) (F : Matrix κ (Fin n) ℝ) (v : Fin n → ℝ) :
    (Fin n → ℝ) →ₗ[ℝ] (ι ⊕ κ → ℝ) :=
  LinearMap.pi fun i ↦ inward (read D F v i) •
    ((LinearMap.proj i).comp (stacked D F).mulVecLin)

theorem T_eval (i : ι ⊕ κ) :
    T D F v y i = inward (read D F v i) * (stacked D F *ᵥ y) i := rfl

theorem T_old {i : ι} (hi : (realMat D *ᵥ v) i = 0) :
    T D F v y (.inl i) = (realMat D *ᵥ y) i := by
  rw [T_eval,read_old,hi,show inward 0 = 1 by simp [inward],one_mul]
  rfl

theorem T_slab (hy : InQ3 D F y) : 0 ≤ T D F v (y-v) := by
  intro i
  have h := slab.mp hy i
  have e : (stacked D F *ᵥ (y-v)) i = read D F y i - read D F v i := by
    simp [read,mulVec_sub]
  change 0 ≤ T D F v (y-v) i
  rw [T_eval,e,inward]
  split_ifs <;> linarith

def old (D : Matrix ι (Fin n) ℤ) (κ : Type) (v : Fin n → ℝ) : Set (ι ⊕ κ) :=
  {i | i.elim (fun j ↦ (realMat D *ᵥ v) j = 0) (fun _ ↦ False)}

theorem old_cases {i : ι ⊕ κ} (hi : i ∈ old D κ v) :
    ∃ j, i = .inl j ∧ (realMat D *ᵥ v) j = 0 := by
  cases i with
  | inl j => exact ⟨j,rfl,hi⟩
  | inr j => exact False.elim hi

theorem T_origin (i : ι ⊕ κ) :
    (i ∈ old D κ v ∧ T D F v (-v) i = 0) ∨
    (T D F v (-v) i = 0 ∧ ∀ x, T D F v x i = 0) ∨ 1/3 ≤ T D F v (-v) i := by
  have h : T D F v (-v) i = inward (read D F v i) * (offset i - read D F v i) := by
    simp [T_eval,read,mulVec_neg]
  rw [h]
  rcases i with i|i
  · by_cases hi : (realMat D *ᵥ v) i = 0
    · exact Or.inl ⟨hi,by simp [hi,offset]⟩
    by_cases hu : (realMat D *ᵥ v) i = 1
    · right; right; norm_num [hu,inward,offset]
    right; left; simp [T_eval,hi,hu,inward]
  · by_cases hl : read D F v (.inr i) = 0
    · right; right; rw [hl]; norm_num [offset,inward]
    by_cases hu : read D F v (.inr i) = 1
    · right; right; rw [hu]; norm_num [offset,inward]
    right; left
    have he : inward (read D F v (.inr i)) = 0 := by rw [inward,ite_eq_right hl,ite_eq_right hu]
    simp only [he,zero_mul,T_eval,forall_const,and_self]

/-- A vertex test stated directly in the original slab. -/
def Vertex (D : Matrix ι (Fin n) ℤ) (F : Matrix κ (Fin n) ℝ) (v : Fin n → ℝ) : Prop :=
  InQ3 D F v ∧ ∀ d, InQ3 D F (v + d) → InQ3 D F (v - d) → d = 0

/-- A price on positions representing the original loss. -/
theorem loss_row (hM : MassRows D F γ) (hL : ConePrice D L) [Fintype ι] :
    ∃ ℓ : ι → ℝ, 0 ≤ ℓ ∧ ∀ x, ℓ ⬝ᵥ (realMat D *ᵥ x) = L x := by
  obtain ⟨c,hc⟩ := extend_loss hM L
  have hp : Price (columns D) c := by
    rintro x ⟨y,rfl⟩ hn
    exact (hL y hn).trans_eq (hc y).symm
  obtain ⟨ℓ,hℓ,he⟩ := nonneg_dual _ hp
  exact ⟨ℓ,hℓ,fun x ↦ (he _ ⟨x,rfl⟩).trans (hc x)⟩

def oldLoss (D : Matrix ι (Fin n) ℤ) (κ : Type) (v : Fin n → ℝ) (ℓ : ι → ℝ) :
    ι ⊕ κ → ℝ := Sum.elim (fun i ↦ if (realMat D *ᵥ v) i = 0 then ℓ i else 0) 0

theorem old_loss {ℓ : ι → ℝ} (hl : 0 ≤ ℓ) : Old (old D κ v) (oldLoss D κ v ℓ) := by
  constructor
  · rintro (i|i)
    · change (0:ℝ) ≤ if _ then _ else _
      split
      · exact hl i
      · exact le_rfl
    · exact le_rfl
  rintro (i|i) hi
  · by_contra hn
    exact hi (ite_eq_right (show (realMat D *ᵥ v) i ≠ 0 from hn))
  · exact False.elim (hi rfl)

variable [Fintype ι] [Fintype κ]

theorem old_eval (ℓ : ι → ℝ) : oldLoss D κ v ℓ ⬝ᵥ T D F v y =
    ∑ i, if (realMat D *ᵥ v) i = 0 then ℓ i * (realMat D *ᵥ y) i else 0 := by
  rw [dotProduct,Fintype.sum_sum_type]
  simp only [oldLoss,Sum.elim_inl,Sum.elim_inr,Pi.zero_apply,zero_mul,sum_const_zero,add_zero]
  apply sum_congr rfl
  intro i _
  split
  · next hi => rw [T_old hi]
  · simp

theorem old_le {ℓ : ι → ℝ} (hl : 0 ≤ ℓ) (hy : 0 ≤ realMat D *ᵥ y) :
    oldLoss D κ v ℓ ⬝ᵥ T D F v y ≤ ℓ ⬝ᵥ (realMat D *ᵥ y) := by
  rw [old_eval]
  apply sum_le_sum
  intro i _
  split
  · exact le_rfl
  exact mul_nonneg (hl i) (hy i)

end GroupOptimization.TrimodularIP.Positive
