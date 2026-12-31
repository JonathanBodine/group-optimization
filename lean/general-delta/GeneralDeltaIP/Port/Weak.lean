import GeneralDeltaIP.Glue.Results
import GeneralDeltaIP.Port.Equality

/-! # Regularity when the comparison loses marker rank

In the reverse steps of c388fcad589b5103 the comparison may have lost
one or both independent coordinates at the port. The surviving binary
relation suffices for the signed dependence argument.
-/

namespace GroupOptimization.GeneralDeltaIP.Binary

variable {ι κ : Type} [Fintype ι] [Fintype κ]
variable {P : Submodule (ZMod 2) (ι → ZMod 2)} {V R : Submodule (ZMod 2) (κ → ZMod 2)}

theorem Regular.matching_triangle_of_covers (hP : Regular P) (hR : Regular R)
    (hcov : Covers 3 V R) {a : Fin 3 → ι} {b : Fin 3 → κ} (ha : Triangle P a)
    (hb : ∀ y ∈ V, y (b 2) = y (b 0) + y (b 1)) :
    Regular (matching P R a b) :=
  hP.matching_triangle_weak hR ha (hcov.triangle hb)

end GroupOptimization.GeneralDeltaIP.Binary
