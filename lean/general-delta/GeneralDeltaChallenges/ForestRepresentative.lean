import GeneralDeltaChallenges.ForestTable

/-! # Choosing the highest remaining edge in each region -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.ForestCode

open Finset Matrix Module Binary Function Cap Saturation
open ForestLift StarRepair StarCode
open scoped Classical

open GroupSFM GroupSFM.Machine Gain.Reading

variable {N m r : ℕ} {a z : Fin N → Fin m} {F G S : Finset (Fin m)}
    {x y v : Fin m} {e : Fin N} {A : Fin 4 → Finset (Fin m)} {T : ForestLift.Tree (Fin m)} {P : Set (Fin N)} {M : Fin m → Fin N → ℚ} {D : Table N m} {K : Finset (Fin m)} {f : Fin m → Fin m}

def eligible (T : ForestLift.Tree (Fin m)) (K : Finset (Fin m)) (i j : Fin m) :=
  j ∈ T.P i ∧ ∀ z ∈ K, z ∈ T.P i → z ≠ i → j ∉ T.P z

def options (T : ForestLift.Tree (Fin m)) (K : Finset (Fin m)) (i : Fin m) :
    Finset (Fin m) :=
  {j | eligible T K i j ∧ ∀ t, eligible T K i t → T.ht j ≤ T.ht t}

def representative (T : ForestLift.Tree (Fin m)) (K : Finset (Fin m)) (i : Fin m) :=
  prefer i (options T K i)

def Representative : Prop :=
  ∀ {m : ℕ} (T : ForestLift.Tree (Fin m)) (K : Finset (Fin m)),
    (∃ o ∈ K, T.P o = ∅) → T.Regions K (representative T K)

def RepresentativeCode : Prop :=
  ∀ {Ω : Type} {E : Env Ω} {m : Ω → ℕ}
    {T : ∀ i, ForestLift.Tree (Fin (m i))} {K : ∀ i, Finset (Fin (m i))},
    Known E T → SP E (fun i ↦ .mask (K i)) →
    SP E (fun i ↦ Path.labels (representative (T i) (K i)))

end GroupOptimization.GeneralDeltaIP.ForestCode
