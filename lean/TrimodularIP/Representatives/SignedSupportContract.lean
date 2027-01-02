import TrimodularChallenges.SignedSupport
import TrimodularIP.Representatives.Representative
import TrimodularIP.RepresentativeCode.RationalSplit

/-! # Both clauses of Proposition 4.1 in the public statement -/

namespace GroupOptimization.TrimodularIP

open Circuits Representatives GroupSFM.Machine
open scoped Classical

theorem SignedSupportData.toSplit {ι κ : Type} [Fintype ι] {T : Matrix κ ι ℤ}
    {p : ℕ} {h : ι → ℤ} {x y z a b : ι → ℝ} {W₀ : ℝ}
    (s : SignedSupportData T p h x y z a b W₀) :
    SignedSplit (null T) (realVec h) x y z a b ∧ exteriorCost b x y z ≤ 30 * W₀ := by
  refine ⟨⟨s.y_mem,s.z_mem,s.y_nonneg,s.z_nonneg,s.split,s.prices,s.dominates,
    s.agreement,s.positive,s.negative⟩,?_⟩
  rw [mul_comm]
  exact (div_le_iff₀ (by norm_num : (0:ℝ) < 30)).mp s.budget

theorem signedSupportRepresentative : SignedSupportRepresentative := by
  constructor
  · intro ι κ _ _ T p h x y z a b W₀ s
    obtain ⟨g,hg,hcost⟩ := representativeFromSplit (.of_null s.tu) s.modulus s.bound
      s.x_mem s.x_nonneg s.toSplit.1 s.cover s.toSplit.2
    exact ⟨g,fun v hv ↦ hg v (mem_null.mpr hv),hcost⟩
  obtain ⟨program,d,e,run⟩ := RepresentativeCode.timedRepresentativeFromSplit
  refine ⟨program,d,e,?_⟩
  intro m n T p h x y z a b W₀ val input s
  have hn : 0 ≤ x.val := by
    have hx : 0 ≤ LP.toReal x.val := s.x_nonneg
    rwa [← LP.real_zero,LP.cast_le] at hx
  obtain ⟨t,out,he,hcalls,htime,hbits,g,ho,hg,hcost⟩ :=
    run T p h x y z a b W₀ s.tu s.modulus s.bound s.x_mem hn s.toSplit.1 s.cover s.toSplit.2
  have hs : m + n ≤ input.words + input.width := by
    apply le_add_right
    simp only [input,Value.words,Value.integerMatrix,Value.integerVector,Value.rats]
    omega
  refine ⟨t,out,he,hcalls,?_,?_,g,ho,fun v hv ↦ hg v (mem_null.mpr hv),hcost⟩
  · exact htime.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left
      (Nat.add_le_add_right hs _) _))
  exact hbits.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left
    (Nat.add_le_add_right (Nat.add_le_add_right hs _) _) _))

end GroupOptimization.TrimodularIP
