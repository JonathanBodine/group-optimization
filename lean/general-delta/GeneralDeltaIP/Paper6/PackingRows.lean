import GeneralDeltaIP.Paper6.PackingCatalogue
import GeneralDeltaIP.FiniteLP.Results
import GeneralDeltaIP.EdgeMass.Results

/-! # The final ternary packing LP and its dual vertex prices -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Paper.S6.OddPacking

open Finset Stable GroupSFM GroupSFM.Machine GroupConstrainedIP
open scoped Classical

open Matrix Polyhedra IP

variable {n m : ℕ} {G : Stable.Graph (Fin n)} {w : Fin n → ℤ}
    {T : Fin m → Item (Fin n)} {x : Fin m → ℚ}


abbrev Line (n m : ℕ) := Fin m ⊕ Fin n ⊕ Fin n
abbrev count (n m : ℕ) := m + (n+n)

abbrev lines (n m : ℕ) : Stable.Numbering (Line n m) :=
  (Stable.Numbering.fin m).sum ((Stable.Numbering.fin n).sum (Stable.Numbering.fin n))

def coeff (T : Fin m → Item (Fin n)) : Line n m → Fin m → ℤ
  | .inl j, k => if j = k then -1 else 0
  | .inr (.inl v), k => if (T k).visits v then 1 else 0
  | .inr (.inr v), k => if (T k).visits v then -1 else 0

def limit (w : Fin n → ℤ) : Line n m → ℤ :=
  Sum.elim (fun _ ↦ 0) (Sum.elim w (-w))

def mat (T : Fin m → Item (Fin n)) : Mat ℤ (count n m) m :=
  Matrix.of fun i ↦ coeff T ((lines n m).e i)

def rhs (m : ℕ) (w : Fin n → ℤ) : Vec ℤ (count n m) :=
  fun i ↦ limit w ((lines n m).e i)

def gain (T : Fin m → Item (Fin n)) : Vec ℤ m := fun j ↦ if (T j).cycle then 1 else 0

def fill (T : Fin m → Item (Fin n)) (x : Fin m → ℚ) (v : Fin n) :=
  ∑ j, if (T j).visits v then x j else 0

def price (y : Fin (count n m) → ℚ) (v : Fin n) :=
  y ((lines n m).e.symm (.inr (.inl v))) - y ((lines n m).e.symm (.inr (.inr v)))

theorem coeff_small (T : Fin m → Item (Fin n)) (i j) :
    ((mat T) i j).natAbs.size ≤ 1 := by
  rw [mat,of_apply]
  rcases (lines n m).e i with i|⟨i⟩|⟨i⟩ <;> rw [coeff] <;> split <;> decide

theorem dot_rhs (T : Fin m → Item (Fin n)) (x : Fin m → ℚ) :
    intVec ℚ (gain T) ⬝ᵥ x = ∑ j, if (T j).cycle then x j else 0 := by
  simp [dotProduct,gain,intVec,ite_mul]

theorem coeff_eval (T : Fin m → Item (Fin n)) (i : Line n m) (j) :
    overQ (mat T) ((lines n m).e.symm i) j = coeff T i j := by
  change (coeff T ((lines n m).e ((lines n m).e.symm i)) j : ℚ) = _
  rw [Equiv.apply_symm_apply]

theorem sum_lines (n m) (f : Fin (count n m) → ℚ) :
    ∑ i, f i = ∑ i, f ((lines n m).e.symm i) :=
  ((lines n m).e.symm.sum_comp f).symm

theorem mat_eval (T : Fin m → Item (Fin n)) (x : Fin m → ℚ) (i : Line n m) :
    (overQ (mat T) *ᵥ x) ((lines n m).e.symm i) =
      Sum.elim (-x) (Sum.elim (fill T x) (-(fill T x))) i := by
  rcases i with j|v|v <;>
    simp [mulVec,dotProduct,coeff_eval,coeff,fill,ite_mul,← sum_neg_distrib]
  exact sum_congr rfl fun _ _ ↦ by split <;> simp

theorem rhs_eval (w : Fin n → ℤ) (i : Line n m) :
    intVec ℚ (rhs m w) ((lines n m).e.symm i) = limit w i := by
  simp [intVec,rhs]

theorem tr_eval (T : Fin m → Item (Fin n)) (i : Line n m) (j) :
    (overQ (mat T))ᵀ j ((lines n m).e.symm i) = coeff T i j := coeff_eval T i j

theorem transpose_eval (T : Fin m → Item (Fin n)) (y : Fin (count n m) → ℚ) (j : Fin m) :
    ((overQ (mat T))ᵀ *ᵥ y) j = charge (price y) (T j) - y ((lines n m).e.symm (.inl j)) := by
  rw [mulVec,dotProduct,sum_lines n m,Fintype.sum_sum_type,
    Fintype.sum_sum_type]
  simp [tr_eval,coeff,charge,price,ite_mul]
  rw [sub_eq_add_neg,add_comm,← sum_add_distrib]
  congr 1
  exact sum_congr rfl fun _ _ ↦ by split <;> ring

theorem weighted (w : Fin n → ℤ) (y : Fin (count n m) → ℚ) :
    intVec ℚ (rhs m w) ⬝ᵥ y = ∑ v, price y v * w v := by
  rw [dotProduct,sum_lines n m,Fintype.sum_sum_type,
    Fintype.sum_sum_type]
  simp [rhs_eval,limit,price]
  rw [← sub_eq_add_neg,← sum_sub_distrib]
  exact sum_congr rfl fun _ _ ↦ by ring

theorem full (T : Fin m → Item (Fin n)) : (overQ (mat T)).rank = m := by
  have inj : Function.Injective (overQ (mat T)).mulVecLin := by
    intro u v h
    funext j
    have z := congrFun h ((lines n m).e.symm (.inl j))
    simpa [mat_eval] using z
  rw [Matrix.rank,LinearMap.finrank_range_of_inj inj,Module.finrank_pi,Fintype.card_fin]

theorem feasible (h : overQ (mat T) *ᵥ x ≤ intVec ℚ (rhs m w)) :
    0 ≤ x ∧ ∀ v, fill T x v = w v := by
  constructor
  · intro j
    simpa [mat_eval,rhs_eval,limit] using h ((lines n m).e.symm (.inl j))
  intro v
  exact le_antisymm
    (by simpa [mat_eval,rhs_eval,limit] using h ((lines n m).e.symm (.inr (.inl v))))
    (by simpa [mat_eval,rhs_eval,limit] using h ((lines n m).e.symm (.inr (.inr v))))

end GroupOptimization.GeneralDeltaIP.Paper.S6.OddPacking
