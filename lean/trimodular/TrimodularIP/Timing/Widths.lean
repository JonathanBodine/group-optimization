import TrimodularIP.Timing.Ordered
import TrimodularIP.Timing.SmallInteger

/-!
Polynomial register width of the single short call.
-/

noncomputable section

namespace GroupOptimization.TrimodularIP.Short.Translation

open Matrix Polyhedra IP GroupConstrainedIP Certificates GroupSFM GroupSFM.Machine
open scoped Classical



open RationalTape Finset


theorem width_bound {m n e : ℕ} {X : UnitBox (Fin m) n} {w : Vec ℤ n}
    (hQ : ∀ i j, (X.Q i j).natAbs ≤ 2 ^ e) (ha : ∀ i, (X.a i).natAbs ≤ 2 ^ e)
    (hw : ∀ j, (w j).natAbs ≤ 2 ^ e) :
    (X.encoded w).width ≤ e + 3 := by
  refine max_le (Finset.sup_le fun i _ ↦ Finset.sup_le fun j _ ↦ integerSize (hQ i j)) ?_
  exact max_le (Finset.sup_le fun i _ ↦ integerSize (ha i))
    (max_le (Finset.sup_le fun _ _ ↦ Nat.zero_le _) (Finset.sup_le fun j _ ↦ integerSize (hw j)))

def dataBound (n : ℕ) := (n + n*n + (12*n^2 + 1)*n) + 6*n + 3

variable {m n r : ℕ} {X : UnitBox (Fin m ⊕ Fin r) (n+r)} {w : Vec ℤ (n+r)}

theorem query_width (h : SmallCall m n r X w) :
    ((X.reindexRows finSumFinEquiv.symm).encoded w).width ≤ dataBound n + 3 := by
  have hs : 6*n + 3 ≤ dataBound n := by unfold dataBound; omega
  have he := hs.trans (Nat.lt_two_pow_self (n := dataBound n)).le
  refine width_bound ?_ ?_ (fun j ↦ (h.cost j).trans (Nat.pow_le_pow_right (by decide) ?_))
  · intro i j
    change (X.Q (finSumFinEquiv.symm i) j).natAbs ≤ _
    have hh := h.matrix (finSumFinEquiv.symm i) j
    rw [← Int.natCast_natAbs] at hh
    omega
  · intro i
    change (X.a (finSumFinEquiv.symm i)).natAbs ≤ _
    have hh := h.offset (finSumFinEquiv.symm i)
    rw [← Int.natCast_natAbs] at hh
    omega
  unfold dataBound
  omega

end GroupOptimization.TrimodularIP.Short.Translation
