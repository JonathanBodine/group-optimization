import GeneralDeltaChallenges.TimedData
import GeneralDeltaIP.BorderTranspose.Results

/-! # Pullback, reversal, and restriction of timed charts -/

namespace GroupOptimization.GeneralDeltaIP.Timed

open Border Relations Function Matrix
open scoped Classical

private theorem distinct {R C I J S T : Type} [Fintype I]
    (A : Chart R C S T) (p : I → R) (q : J → C)
    (det : detects (pick A p q).entry) : Injective p := by
  intro i j eq
  have zero : (Pi.single i 1 : Bits I) - Pi.single j 1 = 0 := by
    apply det
    funext c
    change ((Pi.single i 1 : Bits I) - Pi.single j 1) ⬝ᵥ
      (fun t ↦ A.entry (p t) (q c)) = 0
    rw [sub_dotProduct, single_dotProduct, single_dotProduct]
    simp [eq]
  by_contra ne
  have same := congrFun (sub_eq_zero.mp zero) i
  simp [ne] at same

theorem pullback : Pullback := by
  intro R C S T I J A p q good K L _ _ a b _ _ bad
  have rows := distinct A (p ∘ a) (q ∘ b) bad.2.2.1
  have cols := distinct (transposeChart A) (q ∘ b) (p ∘ a)
    (transposeObstruction _ bad).2.2.1
  exact good _ _ rows cols bad

theorem reverse : Reverse := by
  intro R C S T P good I J _ _ p q x y
  have eq : table (reversed P) p q x y =
      transposeChart (table P q p (fun j ↦ -y j) (fun i ↦ -x i)) := by
    simp [table, transposeChart, reading, reversed]
  rw [eq]
  intro U V _ _ a b ia ib
  exact Border.transposeValid (table P q p (fun j ↦ -y j) (fun i ↦ -x i))
    (good q p (fun j ↦ -y j) (fun i ↦ -x i)) a b ia ib

theorem restrict : Restrict := by
  intro R C S T I J P p q good K L _ _ a b x y
  exact good (p ∘ a) (q ∘ b) x y

end GroupOptimization.GeneralDeltaIP.Timed
