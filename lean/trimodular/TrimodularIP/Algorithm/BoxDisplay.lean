import TrimodularIP.Algorithm.Recover

/-!
# The explicit outer LP projected onto slacks

The threshold is imposed on the displayed search region. It is absent
from the LP used to find the initial vertex. Each slack has its own
coordinate, even for duplicate input rows.
-/

noncomputable section

namespace GroupOptimization.TrimodularIP.UnitBox

open Matrix Circuits Margin
open scoped Classical

variable {ι : Type} [Fintype ι] {n : ℕ} {X : UnitBox ι n} {x : Fin n → ℝ}
  {ℓ : Fin n → ℤ} {t : ℤ}

abbrev BoxRows (ι : Type) := Option ((ι ⊕ ι) ⊕ (ι ⊕ ι))

def slackRow (X : UnitBox ι n) (i : ι) : ι ⊕ Fin n → ℚ :=
  Sum.elim (Pi.single i 1) (fun j ↦ -(X.Q i j : ℚ))

def boxDisplay (X : UnitBox ι n) (ℓ : Fin n → ℤ) (t : ℤ) :
    Display ι (BoxRows ι) (ι ⊕ Fin n) where
  A := Matrix.of fun j ↦ match j with
    | none => Sum.elim 0 (fun k ↦ -(ℓ k : ℚ))
    | some (.inl (.inl i)) => -Pi.single (.inl i) 1
    | some (.inl (.inr i)) => Pi.single (.inl i) 1
    | some (.inr (.inl i)) => X.slackRow i
    | some (.inr (.inr i)) => -X.slackRow i
  b := fun j ↦ match j with
    | none => -t
    | some (.inl (.inl _)) => 0
    | some (.inl (.inr i)) => if i ∈ X.fixed then 0 else 1
    | some (.inr (.inl i)) => X.a i
    | some (.inr (.inr i)) => -X.a i
  coord := .inl

theorem box_constraints (X : UnitBox ι n) (ℓ : Fin n → ℤ) (t : ℤ) (y : ι ⊕ Fin n → ℝ) :
    let P := X.boxDisplay ℓ t
    realMatrix P.A *ᵥ y ≤ toReal P.b ↔
      X.LPQuery ℓ t (y ∘ Sum.inr) ∧ X.slack (y ∘ Sum.inr) = y ∘ Sum.inl := by
  let P := X.boxDisplay ℓ t
  let x := y ∘ Sum.inr
  let A := realMatrix P.A *ᵥ y
  let d := toReal P.b
  have e₀ : A none = -(realVec ℓ ⬝ᵥ x) := by
    simp [A,P,boxDisplay,mulVec,dotProduct,Fintype.sum_sum_type,realMatrix,x]
  have e₁ (i) : A (some (.inl (.inl i))) = -y (.inl i) := by
    simp [A,P,boxDisplay,mulVec,dotProduct,realMatrix,Pi.single_apply,apply_ite Rat.cast,ite_mul]
  have e₂ (i) : A (some (.inl (.inr i))) = y (.inl i) := by
    simp [A,P,boxDisplay,mulVec,dotProduct,realMatrix,Pi.single_apply,apply_ite Rat.cast,ite_mul]
  have e₃ (i) : A (some (.inr (.inl i))) = y (.inl i) - (realMat X.Q *ᵥ x) i := by
    simp [A,P,boxDisplay,mulVec,dotProduct,Fintype.sum_sum_type,realMatrix,x,slackRow,
      Pi.single_apply,apply_ite Rat.cast,ite_mul,realMat,sub_eq_add_neg]
  have e₄ (i) : A (some (.inr (.inr i))) = -(y (.inl i) - (realMat X.Q *ᵥ x) i) := by
    simp [A,P,boxDisplay,mulVec,dotProduct,Fintype.sum_sum_type,realMatrix,x,slackRow,
      Pi.single_apply,apply_ite Rat.cast,ite_mul,realMat,sub_eq_add_neg]
  change A ≤ d ↔ X.LPQuery ℓ t x ∧ X.slack x = y ∘ Sum.inl
  have t0 : A none ≤ d none ↔ (t:ℝ) ≤ realVec ℓ ⬝ᵥ x := by
    rw [e₀]; simp [d,P,toReal,boxDisplay]
  have t1 (i) : A (some (.inl (.inl i))) ≤ d (some (.inl (.inl i))) ↔ 0 ≤ y (.inl i) := by
    rw [e₁]; simp [d,P,toReal,boxDisplay]
  have t2 (i) : A (some (.inl (.inr i))) ≤ d (some (.inl (.inr i))) ↔
      y (.inl i) ≤ if i ∈ X.fixed then 0 else 1 := by
    rw [e₂]; by_cases hi : i ∈ X.fixed <;> simp [d,P,toReal,boxDisplay,hi]
  have t3 (i) : A (some (.inr (.inl i))) ≤ d (some (.inr (.inl i))) ↔
      y (.inl i) ≤ X.slack x i := by
    rw [e₃]; simp [d,P,toReal,boxDisplay,slack]
  have t4 (i) : A (some (.inr (.inr i))) ≤ d (some (.inr (.inr i))) ↔
      X.slack x i ≤ y (.inl i) := by
    rw [e₄]; simp [d,P,toReal,boxDisplay,slack]
  constructor
  · intro h
    have eq (i) : X.slack x i = y (.inl i) := ((t4 i).mp (h _)).antisymm ((t3 i).mp (h _))
    refine ⟨⟨⟨fun i ↦ ?_,fun i hi ↦ ?_⟩,t0.mp (h _)⟩,funext eq⟩
    · rw [eq]
      exact ⟨(t1 i).mp (h _),((t2 i).mp (h _)).trans (by split <;> norm_num)⟩
    · rw [eq]
      exact ((t2 i).mp (h _)).trans_eq (ite_eq_left hi) |>.antisymm ((t1 i).mp (h _))
  · rintro ⟨⟨hx,ht⟩,he⟩
    have eq (i) : X.slack x i = y (.inl i) := congrFun he i
    rintro (_|((i|i)|(i|i)))
    · exact t0.mpr ht
    · exact (t1 i).mpr ((hx.1 i).1.trans_eq (eq i))
    · apply (t2 i).mpr
      rw [← eq]
      split
      · rename_i hi
        exact (hx.2 i hi).le
      · exact (hx.1 i).2
    · exact (t3 i).mpr (eq i).ge
    · exact (t4 i).mpr (eq i).le

theorem box_region (X : UnitBox ι n) (ℓ) (t) :
    (X.boxDisplay ℓ t).feasible = X.Relaxed ℓ t := by
  ext s
  constructor
  · rintro ⟨y,hy,rfl⟩
    exact ⟨y ∘ Sum.inr,(X.box_constraints ℓ t y).mp hy⟩
  · rintro ⟨x,hx,rfl⟩
    refine ⟨Sum.elim (X.slack x) x,?_,rfl⟩
    exact (X.box_constraints ℓ t _).mpr ⟨hx,rfl⟩

end GroupOptimization.TrimodularIP.UnitBox
