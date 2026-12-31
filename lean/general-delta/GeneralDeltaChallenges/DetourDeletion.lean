import GeneralDeltaChallenges.DetourRows

/-! # Transferring a clique through a deletion and through rational minors -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Detour

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Replication Subdivision BoxGrid Switch

variable {E V I J R : Type} {a z : E → V} {e : E} {C : I → V → ℚ}
    {p b d h k m n : ℕ} {S : Set V}

def keep (e : E) (I : Type) : Others e ⊕ I → E ⊕ I := Sum.map Subtype.val id

def OneDeletion : Prop :=
  ∀ {E I : Type} [Fintype E] [Fintype I] (e : E) (U : Space (E ⊕ I)) (p : ℕ),
    HasMinor U (Clique.gradient (3*p)) → HasMinor (copies U (keep e I)) (Clique.gradient p)

def MinorControl : Prop :=
  ∀ {E I : Type} [Fintype E] [Fintype I] (L : Submodule ℚ (E → ℚ))
    (M : Submodule ℚ (I → ℚ)) (d p : ℕ),
    rho L ≤ d → ¬ HasMinor (modTwo L) (Clique.gradient p) → HasMinor L M →
      rho M ≤ d ∧ ¬ HasMinor (modTwo M) (Clique.gradient ((2*Nat.log 2 d+1)*p))

def moved (d p : ℕ) := 3 * ((2*Nat.log 2 d+1) * p)

def AfterRepair : Prop :=
  ∀ {E I : Type} [Fintype E] [Fintype I] (e : E) (U : Space (E ⊕ I))
    (M : Submodule ℚ (Others e ⊕ I → ℚ)) (d p : ℕ),
    distance (copies U (keep e I)) (modTwo M) ≤ Nat.log 2 d →
    ¬ HasMinor (modTwo M) (Clique.gradient p) →
      ¬ HasMinor U (Clique.gradient (moved d p))

end GroupOptimization.GeneralDeltaIP.Detour
