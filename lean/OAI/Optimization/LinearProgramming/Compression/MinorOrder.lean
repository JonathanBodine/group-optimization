import OAI.Optimization.LinearProgramming.Compression.MinorIndex
import Mathlib.Data.List.Lex
import Mathlib.Data.Nat.Pairing

/-! Keys for comparing requested minors. Constructing a key traverses only its own row
and column selections. The leading size also determines the number of following pairs. -/

namespace OAI
namespace Optimization
namespace LinearProgramming
namespace Compression

private def squareMinorKey {m n : ℕ} (u : SquareMinorIndex m n) : List ℕ :=
  u.1.val :: List.ofFn (fun j => Nat.pair (u.2.1 j).val (u.2.2 j).val)

private theorem squareMinorKey_injective {m n : ℕ} : Function.Injective (@squareMinorKey m n) := by
  rintro ⟨k,r,c⟩ ⟨l,t,d⟩ h
  obtain ⟨hk, hrest⟩ := List.cons.inj h
  obtain rfl := Fin.ext hk
  have hp := List.ofFn_injective hrest
  have he (j : Fin k.val) : (r j).val = (t j).val ∧ (c j).val = (d j).val :=
    Nat.pair_eq_pair.mp (congrFun hp j)
  have hr : r = t := DFunLike.ext _ _ fun j => Fin.ext (he j).1
  have hc : c = d := DFunLike.ext _ _ fun j => Fin.ext (he j).2
  rw [hr, hc]

/-- Matrix selector, minor size, and the pair of row/column positions at each location. -/
def pairMinorKey {rD rE n : ℕ} : PairMinorIndex rD rE n → List ℕ
  | .inl u => 0 :: squareMinorKey u
  | .inr u => 1 :: squareMinorKey u

theorem pairMinorKey_injective {rD rE n : ℕ} : Function.Injective (@pairMinorKey rD rE n) := by
  rintro (u | u) (v | v) h
  · exact congrArg Sum.inl (squareMinorKey_injective (List.cons.inj h).2)
  · exact (Nat.zero_ne_one (List.cons.inj h).1).elim
  · exact (Nat.one_ne_zero (List.cons.inj h).1).elim
  · exact congrArg Sum.inr (squareMinorKey_injective (List.cons.inj h).2)

/-- Lexicographic order is calculated on the two keys. Membership in the universe of minors
is never enumerated to decide a comparison. The subtype of nonzero minors inherits this order. -/
instance pairMinorIndexLinearOrder (rD rE n : ℕ) : LinearOrder (PairMinorIndex rD rE n) :=
  LinearOrder.lift' pairMinorKey pairMinorKey_injective

end Compression
end LinearProgramming
end Optimization
end OAI
