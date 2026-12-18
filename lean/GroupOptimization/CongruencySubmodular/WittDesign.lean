import GroupOptimization.FirstAppendices.Reward
import GroupOptimization.CongruencySubmodular.Families

/-!
# Proposition A.1. Lower bound from the Witt design
-/

noncomputable section
namespace GroupOptimization

namespace CongruencySubmodular

open Finset GroupOptimization.Positive

/-- Proposition A.1 (Lower bound from the Witt design). On 23 points some integer
supermodular F vanishes at ∅, is negative on nonempty sets of size divisible by six
and has positive sets of transversal number six. Thus Enum(5) can miss an optimum
for one cardinality congruence modulo six. -/
theorem wittDesign :
    ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V), Fintype.card V = 23 ∧
      ∃ F : Finset V → ℤ,
        Supermodular univ F ∧ F ∅ = 0 ∧
        (∀ X, X ≠ ∅ → 6 ∣ X.card → F X < 0) ∧
        IsLeast {k : ℕ | ∃ P : Finset V, P.card = k ∧ ∀ X, 0 < F X → (X ∩ P).Nonempty} 6 ∧
        -- Apply the failure test of Appendix A to the set objective −F.
        ∃ r : Fin 6, EnumerationFailsModSix univ (-F) r.val := by
  obtain ⟨n,hs,h0,hn,hit,lb,opt,miss⟩ := Witt.six
  refine ⟨Witt.Point, inferInstance, inferInstance, n, Witt.reward, ?_, h0, hn,
    ⟨hit, ?_⟩, 0, enumerationFailure opt miss⟩
  · intro X Y _ _
    simpa only [Pi.neg_apply, ← neg_add, neg_le_neg_iff] using hs X Y
  rintro k ⟨P,rfl,hP⟩
  exact lb P hP

end CongruencySubmodular

end GroupOptimization
