import OAI.Optimization.LinearProgramming.Lattice.Radix
import OAI.Optimization.LinearProgramming.RAM.Array
import OAI.Optimization.LinearProgramming.RAM.ArrayFill

/-! The fixed scalar-RAM instruction sequence for one signed Horner update. -/

namespace OAI
namespace Optimization
namespace LinearProgramming
namespace Lattice
namespace RadixRAM

open OAI.Optimization.LinearProgramming.RAM

/-- Appending a signed digit is a single Horner update of the paper's radix expansion. -/
theorem radixVector_append_digit {ι : Type*} (B : ℤ) (zs : List (ι → ℤ)) (z : ι → ℤ) (i : ι) :
    radixVector B (zs ++ [z]) i = B * radixVector B zs i + z i := by
  have h (ds : List ℤ) : radixDigits B (ds ++ [z i]) = B * radixDigits B ds + z i := by
    induction ds with
    | nil => simp [radixDigits]
    | cons a ds ih => simp [radixDigits, ih, pow_succ]; ring
  simpa only [radixVector_apply, List.map_append, List.map_cons, List.map_nil] using h (zs.map (fun v ↦ v i))

end RadixRAM
end Lattice
end LinearProgramming
end Optimization
end OAI
