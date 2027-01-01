import GeneralDeltaChallenges.Glue
import GeneralDeltaChallenges.PortMarks
import GeneralDeltaChallenges.SignRegular

/-! # The joins in Appendix E. The common boundary may have arbitrary dimension -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Astra.Approx.Boundary

open Matrix Polyhedra IP GroupConstrainedIP GroupSFM GroupSFM.Machine
open scoped Classical

open Binary Replication Module

abbrev Bits (E : Type) := E → ZMod 2
abbrev Space (E : Type) := Submodule (ZMod 2) (Bits E)

variable {X Y P : Type} {U : Space (X ⊕ P)} {V : Space (Y ⊕ P)}
  {W : Space (X ⊕ Y)} {B : Space P}

def join (U : Space (X ⊕ P)) (V : Space (Y ⊕ P)) :=
  copies (matching U V Sum.inr Sum.inr) (Sum.map Sum.inl Sum.inl)

def side (U : Space (X ⊕ P)) (B : Space P) :=
  copies U Sum.inr = B ∧ ∀ p, Sum.elim (0 : Bits X) p ∈ U → p = 0

/-- The hypothesis on the dual is the matched cycle description from
Corollary 6.5, also valid with all outside separators retained as physical
labels. The common image B has rank zero, one or two in the application. -/
def RowJoin : Prop :=
  ∀ {X Y P : Type} [Fintype X] [Fintype Y] [Fintype P]
    (U : Space (X ⊕ P)) (V : Space (Y ⊕ P)) (W : Space (X ⊕ Y)) (B : Space P),
    side U B → side V B → finrank (ZMod 2) B ≤ 2 →
    dual W = join (dual U) (dual V) →
    W = join U V ∧ cutOrder W (Set.range Sum.inl) = finrank (ZMod 2) B ∧
      cutOrder W (Set.range Sum.inl) ≤ 2

end GroupOptimization.GeneralDeltaIP.Astra.Approx.Boundary
