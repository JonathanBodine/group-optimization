import GeneralDeltaChallenges.ForestSearch

/-! # Path membership by bounded parent iteration -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.ForestCode

open Finset Matrix Module Binary Function Cap Saturation
open ForestLift StarRepair StarCode
open scoped Classical

open GroupSFM GroupSFM.Machine Gain.Reading

variable {N m r : ℕ} {a z : Fin N → Fin m} {F G S : Finset (Fin m)}
    {x y v : Fin m} {e : Fin N} {A : Fin 4 → Finset (Fin m)} {T : ForestLift.Tree (Fin m)}

def visits (up : Fin m → Fin m) (v : Fin m) : Set (Fin m) :=
  {t | up t ≠ t ∧ ∃ j : Fin m, up^[j.val] v = t}

def Traversal : Prop :=
  ∀ {m : ℕ} (T : ForestLift.Tree (Fin m)), Valid T →
    (∀ v, v ∈ T.P v ↔ T.up v ≠ v) → (∀ v, T.ht v ≤ m) → ∀ v, T.P v = visits T.up v

def WalkCode : Prop :=
  ∀ {Ω : Type} {E : Env Ω} {m j : Ω → ℕ}
    {up : ∀ i, Fin (m i) → Fin (m i)} {v : ∀ i, Fin (m i)},
    SP E (fun i ↦ Path.labels (up i)) → SP E (fun i ↦ .idx (v i).val) →
    SP E (fun i ↦ .idx (j i)) → SP E (fun i ↦ .idx ((up i)^[j i] (v i)).val)

def PathsCode : Prop :=
  ∀ {Ω : Type} {E : Env Ω} {m : Ω → ℕ} {T : ∀ i, ForestLift.Tree (Fin (m i))},
    (∀ i, Valid (T i)) → (∀ i v, v ∈ (T i).P v ↔ (T i).up v ≠ v) →
    (∀ i v, (T i).ht v ≤ m i) →
    SP E (fun i ↦ Path.labels (T i).up) →
    SP E (fun i ↦ Value.vec (m i) fun v ↦ .mask ((T i).P v).toFinset)

end GroupOptimization.GeneralDeltaIP.ForestCode
