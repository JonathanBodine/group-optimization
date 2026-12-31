import GeneralDeltaIP.TableRestore.Results
import GeneralDeltaIP.TableSection.Results
import GeneralDeltaIP.TableDefect.Results

/-! # Normalizing the block comparison with the original pivots -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.TableEdit

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Replication

variable {E I M J C H : Type} {f g u v : Bits I →ₗ[ZMod 2] Bits E}
    {U W : Space E} {t : E → C} {p : I → E} {X Y : Set E} {k m n : ℕ}

theorem normalize : Normalize := by
  intro E I C _ _ _ p t f W id closed
  obtain ⟨g,inv,good⟩ := sectionMap W p t closed
  obtain ⟨h,i,r,c⟩ := restore p t f g id good
  exact ⟨h,i,r,c.trans (defect p f g W id inv)⟩

end GroupOptimization.GeneralDeltaIP.TableEdit
