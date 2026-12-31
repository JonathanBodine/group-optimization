import GeneralDeltaChallenges.RationalWallInput

/-! # Deleting the direct link after exchanging a path -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Detour

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Replication Subdivision BoxGrid Switch

variable {E V I J R : Type} {a z : E → V} {e : E} {C : I → V → ℚ}
    {p b d h k m n : ℕ} {S : Set V}

abbrev Others (e : E) := {i : E // i ≠ e}

def rest (e : E) (a : E → V) := a ∘ (Subtype.val : Others e → E)

def Bypass (a z : E → V) (e : E) := Tied (rest e a) (rest e z) Set.univ

def Constant : Prop :=
  ∀ {E V K : Type} (a z : E → V) (e : E), Bypass a z e →
    ∀ w : V → K, (∀ i, i ≠ e → w (a i) = w (z i)) → ∀ v u, w v = w u

open Tracks Wall

variable {r : ℕ} {D : Link r → ℕ} {l : Link r} {P Q : Site r}

def WallBypass : Prop :=
  ∀ (r : ℕ) (l : Link r), 10 ≤ r → Bypass (lo r) (hi r) l

def Subdivided : Prop :=
  ∀ {E V : Type} (a z : E → V) (D : E → ℕ) (l : E),
    D l = 0 → Bypass a z l → Bypass (source a D) (target z D) ⟨l,0⟩

end GroupOptimization.GeneralDeltaIP.Detour
