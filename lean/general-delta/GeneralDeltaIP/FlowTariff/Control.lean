import GeneralDeltaIP.FlowTariff.Rows
import GeneralDeltaIP.FlowCone.Results
import GeneralDeltaIP.FlowCone.Parity

/-! # Reading the rate, individual edge charges and private heights -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Flow.Cone.Tariff

open Finset Matrix
open scoped Classical

open FiniteLP

variable {V I : Type} [LinearOrder V] [Fintype V] [Fintype I]
  {f : I → Dart V} {c : I → ℤ} {trial : Bool} {Z : Witness (Row I) (Col V I)}

structure Control (f : I → Dart V) (x : Col V I → ℤ) : Prop where
  diag : ∀ i, charge x i i ≤ 0
  gap : ∀ i, -charge x i i ≤ level x i (low (f i)) - level x i (high (f i))
  other : ∀ i j, i ≠ j →
    |level x i (low (f j)) - level x i (high (f j))| ≤ charge x i j

variable {x : Col V I → ℤ}

omit [Fintype I] [Fintype V] in
theorem control_iff :
    Control f x ↔ ∀ i j d, slope i j d * (level x i (low (f j)) - level x i (high (f j))) +
      factor i j d * charge x i j ≤ 0 := by
  constructor
  · intro h i j d
    by_cases e : i = j
    · subst j
      have a := h.diag i
      have b := h.gap i
      cases d <;> simp [slope,factor] <;> omega
    have a := abs_le.mp (h.other i j e)
    cases d <;> simp [slope,factor,e,sgn] <;> omega
  intro h
  constructor
  · intro i
    simpa [slope,factor] using h i i false
  · intro i
    have a := h i i true
    simp [slope,factor] at a
    omega
  intro i j ne
  have a := h i j true
  have b := h i j false
  simp [slope,factor,ne,sgn] at a b
  exact abs_le.mpr (by constructor <;> omega)

def lhs (f : I → Dart V) (x : Col V I → ℤ) (j : I) :=
  rate x + (Values f j ⬝ᵥ price x + ∑ i, charge x i j)

theorem primal_iff (r : ℤ) :
    (model f c trial).A *ᵥ x ≤ r • (model f c trial).b ↔
    (rate x ≤ 0 ∧ (trial = false → rate x = 0)) ∧
    Control f x ∧ ∀ j, lhs f x j ≤ r * c j := by
  rw [control_iff]
  constructor
  · intro h
    have a := h (.inl true)
    have b := h (.inl false)
    rw [cap_int] at a b
    refine ⟨?_,?_,?_⟩
    · cases trial <;> simp [cap,model] at a b ⊢ <;> omega
    · intro i j d
      have k := h (.inr (.inr (i,j,d)))
      rw [bound_int] at k
      simpa [model] using k
    intro i
    have k := h (.inr (.inl i))
    rw [main_int] at k
    exact k
  rintro ⟨⟨a,b⟩,h,w⟩ (d|j|⟨i,j,d⟩)
  · rw [cap_int]
    cases d <;> cases trial <;> simp [cap,model] at b ⊢ <;> omega
  · rw [main_int]
    exact w j
  rw [bound_int]
  simpa [model] using h i j d

theorem probe (h : (model f c true).Cert Z) (hx : Control f x) (r : rate x ≤ 0) :
    (Z.q:ℤ) * rate x ≤ usage Z.y ⬝ᵥ lhs f x := by
  have eq : (Z.q:ℤ) * rate x = Z.y ⬝ᵥ ((model f c true).A *ᵥ x) := by
    rw [dotProduct_mulVec,← mulVec_transpose,h.dual,smul_dotProduct,smul_eq_mul,obj_int]
    rfl
  rw [eq,dotProduct,Fintype.sum_sum_type,Fintype.sum_sum_type]
  have neg (i : Row I) (hi : ((model f c true).A *ᵥ x) i ≤ 0) :
      Z.y i * ((model f c true).A *ᵥ x) i ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (h.nonneg _) hi
  refine (add_le_of_nonpos_left (sum_nonpos fun d _ ↦ neg _ ?_)).trans
    ((add_le_of_nonpos_right (sum_nonpos fun b _ ↦ neg _ ?_)).trans ?_)
  · rw [cap_int]
    simpa [cap]
  · obtain ⟨i,j,d⟩ := b
    rw [bound_int]
    exact control_iff.mp hx i j d
  exact (sum_congr rfl fun j _ ↦ by rw [main_int]; rfl).le

end GroupOptimization.GeneralDeltaIP.Flow.Cone.Tariff
