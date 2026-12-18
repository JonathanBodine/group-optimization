import OAI.Optimization.LinearProgramming.Compression.Commit
import OAI.Optimization.LinearProgramming.Compression.ProxyOracle
import OAI.Optimization.LinearProgramming.Lattice.Oracle

/-! Committing to a generator vector with exact rational sign tests on only the listed generators.
The query count here counts the calls of the interactive rounding procedure. -/

namespace OAI
namespace Optimization
namespace LinearProgramming
namespace Compression

open scoped BigOperators
open SignType

/-- The logarithmic proxy assigned to each entry of the current finite generator list. -/
noncomputable def generatorProxy {d : ℕ} (fuel k : ℕ) (magnitude : Fin d → ℚ) (i : Fin d) : ℝ :=
  logProxyValue k (magnitude i) (logProxyNumerator fuel k (magnitude i))

/-- A homogeneous dot product on `(proxy,1)` is one affine sign test on the list of generators. -/
def generatorSign {d : ℕ} (fuel k : ℕ) (magnitude : Fin d → ℚ) (a : Fin (d+1) → ℤ) : SignType :=
  match logProxySign fuel k (a (Fin.last d)) (fun i ↦ a i.castSucc) magnitude with
  | .lt => -1
  | .eq => 0
  | .gt => 1

theorem generatorSign_correct {d : ℕ} (fuel k : ℕ) (magnitude : Fin d → ℚ)
    (hm : ∀ i, 0 < magnitude i) (a : Fin (d+1) → ℤ) :
    generatorSign fuel k magnitude a =
      sign (dotProduct (Lattice.realCoordinates a) (Fin.snoc (generatorProxy fuel k magnitude) 1)) := by
  let w : ℝ := a (Fin.last d) + ∑ i : Fin d, (a i.castSucc : ℝ) * generatorProxy fuel k magnitude i
  have hw : dotProduct (Lattice.realCoordinates a) (Fin.snoc (generatorProxy fuel k magnitude) 1) = w := by
    simp [w, dotProduct, Lattice.realCoordinates, Fin.sum_univ_castSucc, add_comm]
  rw [hw]
  unfold generatorSign
  rw [logProxySign_correct fuel k _ _ magnitude hm]
  change (match (if w < 0 then Ordering.lt else if 0 < w then .gt else .eq) with
    | .lt => (-1 : SignType) | .eq => 0 | .gt => 1) = sign w
  rcases lt_trichotomy w 0 with h | h | h
  · simp [h, sign_neg h]
  · simp [h]
  · simp [h, h.not_gt, sign_pos h]

end Compression
end LinearProgramming
end Optimization
end OAI
