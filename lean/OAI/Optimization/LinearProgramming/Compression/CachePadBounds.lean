import OAI.Optimization.LinearProgramming.Compression.NativeCache

/-! Padding an epoch query for the shared magnitude oracle preserves its actual exponent
budget and its coefficient widths. The trailing affine constant stays in the last slot. -/
namespace OAI
namespace Optimization
namespace LinearProgramming
namespace Compression

open scoped BigOperators

@[simp] theorem padEpochQuery_sum_abs {g : ℕ} (a : Fin (g+1) → ℤ) :
    (∑ i, |padEpochQuery a i|) = ∑ i, |a i| := by
  simp only [padEpochQuery,Fin.sum_univ_castSucc,Fin.snoc_last,Fin.snoc_castSucc,abs_zero,add_zero]

end Compression
end LinearProgramming
end Optimization
end OAI
