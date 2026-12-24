import TrimodularChallenges.Split
import TrimodularIP.Toolkit.SplitTimed
import TrimodularIP.Sites.MarkRounding

/-! # Both parts of Lemma 2.2, including the machine for part (b) -/

namespace GroupOptimization.TrimodularIP

open Matrix Circuits Sites Representatives

theorem DivisibleMarks.integral {ι : Type} [Fintype ι] {V : Submodule ℝ (ι → ℝ)}
    {S : Finset ι} {p : ℕ} (h : DivisibleMarks V S p) :
    IntegralOn V ((p : ℝ)⁻¹ • marks S) := by
  intro z hz
  rw [smul_dotProduct,smul_eq_mul,marks_dot,← div_eq_inv_mul]
  exact h z hz

theorem markRoundingAndSplit : MarkRoundingAndSplit := by
  constructor
  · intro ι ρ _ _ T S ht
    obtain ⟨ha,hb⟩ := tu_mark_rounding ht S
    exact ⟨ha,fun p hp h ↦ hb p hp h.integral⟩
  obtain ⟨program,d,e,run⟩ := Toolkit.timedSplit
  refine ⟨program,d,e,?_⟩
  intro m n T S p ht hp h
  exact run T S p ht hp h.integral

end GroupOptimization.TrimodularIP
