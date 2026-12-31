import GeneralDeltaIP.MarkedLinks.Results
import GeneralDeltaIP.RobustMarks.Results
import GeneralDeltaIP.Persistent.Results

/-! # Reduction to arbitrarily long robustly marked paths -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Flow

open Finset Matrix Module Cap
open scoped Classical

open Packing

theorem Persistent.mono {I V : Type} {f : I → Dart V} {R : Finset V} {m n : ℕ}
    (h : Persistent f R n) (le : m ≤ n) : Persistent f R m :=
  fun X size ↦ h X (size.trans le)

theorem pathReduction : PathReduction := by
  intro exclude p a _ _
  obtain ⟨d,pos,avoid⟩ := exclude p a
  refine ⟨(p+1)*(2*d*(d+1)),?_⟩
  intro V I _ _ f R pack _ lim keep
  have size : d ≤ (p+1)*(2*d*(d+1)) := by
    exact (show d ≤ 2*d by omega).trans ((Nat.le_mul_of_pos_right _ (by omega)).trans
      (Nat.le_mul_of_pos_left _ (by omega)))
  obtain ⟨L,A,trail,sub,robust⟩ := robustMarks f R p d pos pack keep
  have stable := keep.mono size
  exact avoid f R pack lim L A trail sub robust.1 (markedLinks _ _ _ _ stable robust) robust stable

end GroupOptimization.GeneralDeltaIP.Flow
