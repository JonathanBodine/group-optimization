import GroupOptimization.DeltaModularIP.Shared.Device.SplitImage
import GroupOptimization.DeltaModularIP.Shared.Wall.Geometry

/-! # The quantitative interface for the two wall arguments -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Wall

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Triangular Device GroupOptimization.DeltaModularIP.Shared.Flag

variable {E M I : Type} {U : Space E} {V : Space M}
    {k h b i q n m : ℕ} {g : ℕ → ℕ}

def Settings (D p : ℕ) (g : ℕ → ℕ) :=
  2 ≤ D ∧ 5 ≤ p ∧ Monotone g ∧ ∀ w, 0 < g w

def Test [Fintype E] (D p : ℕ) (g : ℕ → ℕ) (L : Submodule ℚ (E → ℚ)) :=
  rho L ≤ D ∧ Minimum.Controlled (modTwo L) g ∧
    ¬ HasMinor (modTwo L) (Clique.gradient p) ∧ ¬ HasMinor (dual (modTwo L)) (Clique.gradient p)

def Patch (U : Space E) (n : ℕ) :=
  ∃ S : Set E, Regular (project U S) ∧ HasMinor (project U S) (Grid.gradient n)

def Joined [Fintype E] (U : Space E) (h w : ℕ) :=
  ∃ (M I : Type) (_ : Fintype M) (_ : Fintype I) (V : Space M) (Z : Space I),
    Step U V h ∧ Step V Z h ∧ WidthJoin Z h w

/-- The threshold demand may depend on the edit budget. This permits a
bound obtained only on a subsequence, as in the first compression. -/
def Crossing : Prop :=
  ∀ D p g, Settings D p g → ∀ need : ℕ → ℕ, ∃ H n : ℕ,
    ∀ {E : Type} [Fintype E] (L : Submodule ℚ (E → ℚ)),
      Test D p g L → Patch (modTwo L) n → ∃ h ≤ H, Joined (modTwo L) h (need h)

abbrev Pattern := ∀ {I : Type} [Fintype I], Space I → ℕ → Prop

def Start (P : Pattern) :=
  ∀ D p g, Settings D p g → ∀ need : ℕ → ℕ, ∃ H n : ℕ,
    ∀ {E : Type} [Fintype E] (L : Submodule ℚ (E → ℚ)),
      Test D p g L → Patch (modTwo L) n →
        ∃ h ≤ H, ∃ (M : Type) (_ : Fintype M) (V W : Space M),
          Step (modTwo L) V h ∧ distance V W ≤ h ∧ P W (need h)

def Finish (P : Pattern) :=
  ∀ k : ℕ, ∃ b : ℕ, ∀ w : ℕ, 1 ≤ w → ∃ r : ℕ,
    ∀ {E : Type} [Fintype E] (W : Space E), nonregularity W ≤ k → P W r →
    ∃ (I : Type) (_ : Fintype I) (Z : Space I), Compression W Z ∧ WidthJoin Z b w

end GroupOptimization.DeltaModularIP.Shared.Wall

end

/-! # Starting the two compressions on a specified exact binary wall -/

