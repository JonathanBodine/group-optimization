import GeneralDeltaChallenges.PortRigidity

/-! # Simultaneous column signs for two nested spaces -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.PortSign

open Finset Matrix Module Function
open Binary
open scoped Classical

variable {ι : Type} [Fintype ι] {K H R : Submodule ℚ (ι → ℚ)} {X : Set ι}

def flip (X : Set ι) (x : ι → ℚ) : ι → ℚ := fun i ↦ if i ∈ X then -x i else x i

def Matches (X : Set ι) (K L : Submodule ℚ (ι → ℚ)) := ∀ x, x ∈ K ↔ flip X x ∈ L

def SingleMatch : Prop :=
  ∀ {ι : Type} [Fintype ι] (K L : Submodule ℚ (ι → ℚ)),
    Cap.rho K = 1 → Cap.rho L = 1 → Saturation.modTwo K = Saturation.modTwo L →
    ∃ X, Matches X K L

def Combine : Prop :=
  ∀ {ι : Type} [Fintype ι] {K R U V : Submodule ℚ (ι → ℚ)}
    {f g : Form ι} {X Y : Set ι},
    linked K → triangle K f g → R = silent K f g → V ≤ U →
    Matches X K U → Matches Y R V →
    ∃ Z, Matches Z K U ∧ Matches Z R V

def Simultaneous : Prop :=
  ∀ {ι : Type} [Fintype ι] {K R U V : Submodule ℚ (ι → ℚ)} {f g : Form ι},
    Cap.rho K = 1 → Cap.rho R = 1 → Cap.rho U = 1 → Cap.rho V = 1 →
    Saturation.modTwo K = Saturation.modTwo U → Saturation.modTwo R = Saturation.modTwo V →
    linked K → triangle K f g → R = silent K f g → V ≤ U →
    ∃ Z, Matches Z K U ∧ Matches Z R V

end GroupOptimization.GeneralDeltaIP.PortSign
