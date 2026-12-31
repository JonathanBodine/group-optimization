import GeneralDeltaChallenges.StableValue
import TrimodularIP.SearchCode.Binary

/-! # Calling a stable set value program on an encoded subproblem -/

namespace GroupOptimization.GeneralDeltaIP.Stable

open GroupSFM.Machine TrimodularIP.Margin

theorem callValue {r : ℕ} (code : ValueAt r) {Ω : Type} {src : Ω → Value} {n : Ω → ℕ}
    {G : ∀ i, Graph (Fin (n i))} {A : ∀ i, Finset (Fin (n i))} {w : ∀ i, Fin (n i) → ℤ}
    (arg : Binary src (fun i ↦ input (G i) (A i) (w i)))
    (pack : ∀ i, Pack (G i) (A i) r) :
    Binary src (fun i ↦ .rat (alpha (G i) (A i) (w i))) := by
  obtain ⟨q,d,e,run⟩ := code
  exact arg.seq (Binary.of_runs (q := q) (d := d) (e := e) fun i ↦ run _ _ _ (pack i))

end GroupOptimization.GeneralDeltaIP.Stable
