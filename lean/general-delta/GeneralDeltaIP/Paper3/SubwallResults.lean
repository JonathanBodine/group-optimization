import GeneralDeltaIP.Paper3.SubwallReach
import GeneralDeltaIP.Paper3.SubwallCharges
import GeneralDeltaIP.Paper3.BinaryWall
import GeneralDeltaIP.RegularFromCap.Saturated

/-!
# Theorem 3.16. Correctness and a uniform bound in the finite-table model
-/

noncomputable section

set_option autoImplicit false

namespace GroupOptimization.GeneralDeltaIP.Paper.S3

namespace Subwall.Search

variable {E V I : Type} {a b : E → V} {L : Submodule ℚ (E → ℚ)} {m n r t d B k : ℕ}


theorem correct : Correct := by
  intro ops d B t ht E I V _ _ _ L f a b G cap inj near
  have bound := read_cost cap inj near
  exact ⟨reach ops ht G (bound.trans (Nat.le_add_right _ 2)),charge ops ht _ G⟩

theorem polynomial : Polynomial :=
  ⟨RecoverRegular.saturatedCode,orientationTest,install,choices,correct⟩

end Subwall.Search

end GroupOptimization.GeneralDeltaIP.Paper.S3

namespace GroupOptimization.GeneralDeltaIP.Paper.S3

theorem gridProjections : GridProjections :=
  ⟨binaryWall,Subwall.linearOrder,Subwall.Search.polynomial⟩

end GroupOptimization.GeneralDeltaIP.Paper.S3
