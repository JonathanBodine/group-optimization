import GroupOptimization.DeltaModularIP.Shared.Detour.Wall

/-! # Finding a rational line of cap greater than one -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.CapPrune

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Replication Prune Block Detour

variable {E V I J M : Type} {n m d k : ℕ} {L : Submodule ℚ (E → ℚ)}
    {S P W D R : Set E} {U X : Space E} {Y : Space I}

def Deviates (x : E → ℚ) := ∃ i j, x i ≠ 0 ∧ x j ≠ 0 ∧ x i ≠ x j ∧ x i ≠ -x j

end GroupOptimization.DeltaModularIP.Shared.CapPrune

end

/-! # Binary patterns tolerant of a bounded change in dimension -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.CapPrune

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Replication Prune Block Detour

variable {E V I J M : Type} {n m d k : ℕ} {L : Submodule ℚ (E → ℚ)}
    {S P W D R : Set E} {U X : Space E} {Y : Space I}

def Stable (F : ℕ → Type) [∀ n, Fintype (F n)] (B : ∀ n, Space (F n)) :=
  ∀ k m : ℕ, ∃ n : ℕ, ∀ {E : Type} [Fintype E] (U V : Space E),
    distance U V ≤ k → HasMinor U (B n) → HasMinor V (B m)

def Shrink (F : ℕ → Type) [∀ n, Fintype (F n)] (B : ∀ n, Space (F n)) :=
  ∀ m, ∃ n, Thin (B n) (B m)

def Copies (F : ℕ → Type) [∀ n, Fintype (F n)] (B : ∀ n, Space (F n)) :=
  ∀ m, ∃ n, HasMinor (B n) (triples (B m))

end GroupOptimization.DeltaModularIP.Shared.CapPrune

end

/-! # A rank-one witness for strict cap descent -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.CapPrune

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Replication Prune Block Detour

variable {E V I J M : Type} {n m d k : ℕ} {L : Submodule ℚ (E → ℚ)}
    {S P W D R : Set E} {U X : Space E} {Y : Space I}

def Witness [Fintype E] (L : Submodule ℚ (E → ℚ)) (W D : Set E) :=
  D ⊆ W ∧ finrank ℚ (project (pinned L D) W) = 1 ∧
    1 < rho (project (pinned L D) W)

end GroupOptimization.DeltaModularIP.Shared.CapPrune

end

/-! # Retaining a prescribed binary minor on a cap-one rational projection -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.CapPrune

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Replication Prune Block Detour

variable {E V I J M : Type} {n m d k : ℕ} {L : Submodule ℚ (E → ℚ)}
    {S P W D R : Set E} {U X : Space E} {Y : Space I}

def IsGood (F : ℕ → Type) [∀ n, Fintype (F n)] (B : ∀ n, Space (F n)) :=
  Copies F B ∧ Shrink F B ∧ Stable F B

def Advance (F : ℕ → Type) [∀ n, Fintype (F n)] (B : ∀ n, Space (F n)) :=
  ∀ d m : ℕ, ∃ n : ℕ, ∀ {E : Type} [Fintype E] (L : Submodule ℚ (E → ℚ)),
    rho L ≤ d → HasMinor (modTwo L) (B n) →
      ∃ S : Set E, (rho (project L S) < rho L ∨ rho (project L S) ≤ 1) ∧
        HasMinor (modTwo (project L S)) (B m)

def Contains (L : Submodule ℚ (E → ℚ)) (Y : Space I) :=
  ∃ (M : Type) (_ : Fintype M) (f : M → E), Injective f ∧
    rho (copies L f) ≤ 1 ∧ HasMinor (modTwo (copies L f)) Y

def Keep (F : ℕ → Type) [∀ n, Fintype (F n)] (B : ∀ n, Space (F n)) :=
  ∀ d m : ℕ, ∃ n : ℕ, ∀ {E : Type} [Fintype E] (L : Submodule ℚ (E → ℚ)),
    rho L ≤ d → HasMinor (modTwo L) (B n) → Contains L (B m)

end GroupOptimization.DeltaModularIP.Shared.CapPrune

end
