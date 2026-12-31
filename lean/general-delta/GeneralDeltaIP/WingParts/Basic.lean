import GeneralDeltaIP.PiecePartition.Results

/-! # Ownership and support of private circuit exports -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Flow

open Finset Matrix Module Cap
open scoped Classical

open Circuits Gain

variable {N h r : ℕ} {M : Matrix (Fin h) (Fin N) ℤ} {P : Matrix (Fin r) (Fin N) ℤ}
  {F : Finset (Fin N)}
variable {I : Type} {x : Fin N → ℤ} {π : Fin N → I} {b : I} {c : ℕ}

theorem portion_part (π : Fin N → I) (b : I) (x : Fin N → ℤ) : Part π b (portion π b x) :=
  fun i hi ↦ by simp [portion,hi]

theorem portion_sum [Fintype I] (π : Fin N → I) (x : Fin N → ℤ) :
    ∑ b, portion π b x = x := by
  funext i
  simp [Finset.sum_apply,portion]

theorem Wings.owner_of_circuit (D : Wings I M P) {z : Fin N → ℤ} (circ : Circuit (null M) z) :
    ∃ b, Part D.owner b z := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp (realVec_eq_zero.not.mp circ.elementary.ne)
  let y := portion D.owner (D.owner i) z
  have nz : y ≠ 0 := fun e ↦ hi (by simpa [y,portion] using congrFun e i)
  have eq : Function.support y = Function.support z := by
    rw [← support_realVec y,← support_realVec z]
    apply circ.elementary.minimal _ (mem_null.mpr
      (D.privateRows z (mem_null.mp circ.elementary.mem) (D.owner i))) (realVec_eq_zero.not.mpr nz)
    rw [support_realVec,support_realVec]
    exact fun j hj ↦ fun eq ↦ hj (by simp [portion,eq])
  refine ⟨D.owner i,?_⟩
  intro j hj
  by_contra ne
  exact (eq.symm.subset (show j ∈ Function.support z from ne))
    (portion_part _ _ _ j hj)

theorem Wings.allowed (D : Wings I M P) {z : Fin N → ℤ} (circ : Circuit (null M) z) :
    Allowed D.links (P *ᵥ z) := by
  obtain ⟨b,hb⟩ := D.owner_of_circuit circ
  exact (D.exports b z circ hb).2.1

theorem Wings.small (D : Wings I M P) : SmallExports M P :=
  fun _ h ↦ (D.allowed h).1

theorem Part.piece {J : Type} [Fintype J] {f : J → Fin N → ℤ}
    (owned : Part π b x) (all : ∀ j, Piece M (f j)) (sum : ∑ j, f j = x) (j : J) :
    Part π b (f j) := by
  intro i hi
  have eq := congrFun sum i
  rw [Finset.sum_apply,owned i hi] at eq
  have nn (k) : 0 ≤ f k i := (all k).word.nn i
  exact le_antisymm ((single_le_sum (fun k _ ↦ nn k) (mem_univ j)).trans_eq eq) (nn j)

theorem Wings.support (D : Wings I M P) (word : Word M x) (owned : Part D.owner b x) :
    OnSites (D.sites b) (P *ᵥ x) := by
  obtain ⟨m,f,all,sum⟩ := piecePartition M D.tu x word
  intro i hi
  rw [← sum,mulVec_sum,Finset.sum_apply]
  exact sum_eq_zero fun j _ ↦ (D.exports b _ (all j).2 (owned.piece all sum j)).1 _ hi

end GroupOptimization.GeneralDeltaIP.Flow
