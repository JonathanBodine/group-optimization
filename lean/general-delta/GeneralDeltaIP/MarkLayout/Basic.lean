import GeneralDeltaChallenges.MarkLayout
import GeneralDeltaIP.Binary.Metric

/-! # Reading all target blocks and exteriors together -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Mark

open Finset Matrix Module Binary Function Block Wing
open scoped Classical

variable {ι : Type} {n : ℕ} {B : Submodule (ZMod 2) (ι → ZMod 2)}
    {D : Fin n → Set ι} {f : Fin n → Fin 3 → ι} {g : Fin n → Ports ι}
    {T : Submodule (ZMod 2) (Panel n → ZMod 2)} {x : ι → ZMod 2}

theorem mem_assembly :
    x ∈ assembly B D f g T ↔ (∀ a, a ∉ ⋃ i, pad D f i → x a = 0) ∧
      (∀ i, restrictCoords (ZMod 2) (D i) x ∈ project B (D i)) ∧ collect g f x ∈ T := by
  rw [assembly,Submodule.mem_inf,Submodule.mem_inf,LinearMap.mem_ker,Submodule.mem_iInf,
    Submodule.mem_comap,and_assoc]
  refine and_congr_left' ?_
  exact ⟨fun h a ha ↦ congrFun h ⟨a,ha⟩,fun h ↦ funext fun i ↦ h _ i.property⟩

end GroupOptimization.GeneralDeltaIP.Mark
