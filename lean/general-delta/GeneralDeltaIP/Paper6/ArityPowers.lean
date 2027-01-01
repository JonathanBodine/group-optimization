import GeneralDeltaIP.Paper6.ArityReach
import GeneralDeltaChallenges.Paper6Reduction

/-! # The original rational equations with prescribed terminal prices -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Paper.S6.Arity.Local

open Finset Matrix Module Binary Function Block
open Polyhedra Schur PortMinor PortSign Clique Relations
open scoped Classical

variable {h m n : ℕ} {B : Input h m n}

def voltage (q : Site m → ℚ) (k : Link m) := q k.val.1 - q k.val.2

theorem pinned_unit (q : Site m → ℚ) (i : Site m) :
    pin q ⬝ᵥ unit i = q i - q (Fin.last m) := by
  cases i using Fin.lastCases with
  | cast j => simp [pin,dotProduct,unit,mul_ite]
  | last => simp [pin,dotProduct,unit]

theorem root_read (q : Site m → ℚ) (k : Link m) :
    (pin q ᵥ* rat (incidence m)) k = voltage q k := by
  change pin q ⬝ᵥ (overQ (incidence m)).col k = _
  rw [incidence_overQ,root,dotProduct_sub,pinned_unit,pinned_unit,sub_sub_sub_cancel_right]
  rfl

theorem pin_ext {q r : Site m → ℚ} (same : voltage q = voltage r) : pin q = pin r :=
  funext fun i ↦ congrFun same (star i)

theorem mem_rows {r : ℕ} {E : Type} (A : Matrix (Fin r) E ℤ) (w : E → ℚ) :
    w ∈ Cap.rowSpace A ↔ ∃ y, y ᵥ* rat A = w := by
  simp only [Cap.rowSpace,Submodule.mem_span_range_iff_exists_fun,vecMul_eq_sum]
  rfl

namespace Input

def bid (y : Fin h → ℚ) (q : Site m → ℚ) :=
  (Sum.elim y (pin q)) ∘ (finSumFinEquiv : Fin h ⊕ Fin m ≃ Fin (h+m)).symm

theorem eval (B : Input h m n) (y : Fin h → ℚ) (q : Site m → ℚ) :
    bid y q ᵥ* rat B.board =
    Sum.elim (y ᵥ* rat B.privateRows + pin q ᵥ* rat B.exportRows) (voltage q) := by
  ext j
  simp only [vecMul,dotProduct]
  rw [← Equiv.sum_comp (finSumFinEquiv : Fin h ⊕ Fin m ≃ Fin (h+m))]
  cases j with
  | inl i => simp [bid,board,rat,Fintype.sum_sum_type,vecMul,dotProduct]
  | inr k =>
    rw [Sum.elim_inr,← root_read]
    simp [bid,board,rat,Fintype.sum_sum_type,vecMul,dotProduct]

theorem bid_onto (u : Fin (h+m) → ℚ) : ∃ y q, bid y q = u := by
  let y : Fin h → ℚ := fun i ↦ u (finSumFinEquiv (.inl i))
  let z : Fin m → ℚ := fun j ↦ u (finSumFinEquiv (.inr j))
  refine ⟨y,Fin.snoc z 0,?_⟩
  ext i
  obtain ⟨i,rfl⟩ := finSumFinEquiv.surjective i
  cases i <;> simp [bid,pin,y,z]

theorem raw_rows (B : Input h m n) (w : Labels m n → ℚ) :
    w ∈ Cap.rowSpace B.board ↔
      ∃ q, B.permits q (w ∘ Sum.inl) ∧ voltage q = w ∘ Sum.inr := by
  rw [mem_rows]
  constructor
  · rintro ⟨u,rfl⟩
    obtain ⟨y,q,rfl⟩ := bid_onto u
    refine ⟨q,?_,?_⟩
    · rw [eval,permits,mem_rows]
      exact ⟨y,(add_sub_cancel_right _ _).symm⟩
    rw [eval]
    rfl
  rintro ⟨q,mem,eq⟩
  obtain ⟨y,hy⟩ := (mem_rows _ _).mp mem
  refine ⟨bid y q,?_⟩
  rw [eval,hy,sub_add_cancel,eq]
  ext (i|i) <;> rfl

end Input

end GroupOptimization.GeneralDeltaIP.Paper.S6.Arity.Local
