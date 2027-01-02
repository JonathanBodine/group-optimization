import GroupOptimization.DeltaModularIP.Shared.Terrain.HeightDisplay

/-! # Pricing a signed factor in a fixed orientation -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Terminals

open GroupSFM GroupSFM.Machine GroupConstrainedIP

/-- The orientation is fixed by the caller. The payload retains both
the frame and the auxiliary signed display. -/
def factor (p : Bool) (q : ℕ) : Gain.Encoding := fun n L y ↦
  ∃ (F : Frame n) (z : Value), F.Valid q ∧ Shore.polar p L = F.space ∧
    Shore.supplied q n F.space z ∧ y = .pair F.encode z

end GroupOptimization.DeltaModularIP.Shared.Terminals

end

/-! # Dispatching on the orientation bit of a reported frame -/

namespace GroupOptimization.DeltaModularIP.Shared.Terminals

theorem factorCases :
    open GroupSFM GroupSFM.Machine GroupConstrainedIP in
    (∀ q, priced (factor false q)) → (∀ q, priced (factor true q)) →
      ∀ q, priced (reported q) := by
  intro direct dual q C pos g
  refine Gain.Cut.weaken ?_ (Gain.Cut.choicePrice _ _ C g
    (direct q C pos g) (dual q C pos g))
  rintro n L y cap ⟨p,F,z,ok,space,data,eq⟩
  refine ⟨cap,?_⟩
  cases p with
  | false => exact .inl ⟨_,eq,F,z,ok,space,data,rfl⟩
  | true => exact .inr ⟨_,eq,F,z,ok,space,data,rfl⟩

end GroupOptimization.DeltaModularIP.Shared.Terminals

/-! # The two pricing tasks for a single signed stack -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Terminals

open Finset Matrix Module Function
open Binary PortMinor PortMap DisplayTree Gain.Reading GroupOptimization.DeltaModularIP.Shared.Flow
open PortLinks Shore
open scoped Classical

/-- The equations prescribe the private and public totals. -/
def FlowPricing : Prop := ∀ q, priced (factor false q)

/-- The space of feasible differences is the row space of the stack. -/
def PotentialPricing : Prop := ∀ q, priced (factor true q)

end GroupOptimization.DeltaModularIP.Shared.Terminals

end
