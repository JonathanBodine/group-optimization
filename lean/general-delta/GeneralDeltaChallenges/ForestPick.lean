import GeneralDeltaChallenges.ForestMachine

/-! # A deterministic common tree edge for each live vertex -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.ForestCode

open Finset Matrix Module Binary Function Cap Saturation
open ForestLift StarRepair StarCode
open scoped Classical

open GroupSFM GroupSFM.Machine Gain.Reading

variable {N m r : ℕ} {a z : Fin N → Fin m} {F G S : Finset (Fin m)}
    {x y v : Fin m} {e : Fin N} {A : Fin 4 → Finset (Fin m)} {T : ForestLift.Tree (Fin m)} {P : Set (Fin N)} {M : Fin m → Fin N → ℚ}

def candidates (a z : Fin N → Fin m) (A : Fin 4 → Finset (Fin m))
    (T : ForestLift.Tree (Fin m)) (P : Set (Fin N)) (v : Fin m) : Finset (Fin N) :=
  {e | v ∈ live T ∧ e ∈ P ∧ adjacent a z e v (T.up v) ∧ ∀ i, onDomain a z A e i}

def pivots (a z : Fin N → Fin m) (A : Fin 4 → Finset (Fin m))
    (T : ForestLift.Tree (Fin m)) (P : Set (Fin N)) :=
  fun v ↦ step ∅ (candidates a z A T P v)

def Selects (a z : Fin N → Fin m) (A : Fin 4 → Finset (Fin m))
    (T : ForestLift.Tree (Fin m)) (P : Set (Fin N))
    (B : ForestLift.Basis T (a ∘ (Subtype.val : P → Fin N)) (z ∘ Subtype.val)) :=
  (∀ v : live T, pivots a z A T P v.val = {(B.atEdge v).val}) ∧
    (∀ v : live T, ∀ i, onDomain a z A (B.atEdge v).val i) ∧
    ∀ v ∉ live T, pivots a z A T P v = ∅

def Pick : Prop :=
  ∀ {N m : ℕ} (a z : Fin N → Fin m) (A : Fin 4 → Finset (Fin m))
    (T : ForestLift.Tree (Fin m)) (P : Set (Fin N)), Sector a z A T P →
    ∃ B, Selects a z A T P B

def PivotCode : Prop :=
  ∀ {Ω : Type} {E : Env Ω} {N m r : Ω → ℕ}
    {H : ∀ i, Matrix (Fin (r i)) (Fin (N i)) ℤ}
    {a z : ∀ i, Fin (N i) → Fin (m i)}
    {A : ∀ i, Fin 4 → Finset (Fin (m i))} {T : ∀ i, ForestLift.Tree (Fin (m i))}
    {P : ∀ i, Set (Fin (N i))},
    SP E (fun i ↦ pack (H i) (a i) (z i)) → (∀ j, SP E (fun i ↦ .mask (A i j))) →
    Known E T → SP E (fun i ↦ .mask (P i).toFinset) →
    SP E (fun i ↦ Value.vec (m i) fun v ↦ .mask (pivots (a i) (z i) (A i) (T i) (P i) v))

end GroupOptimization.GeneralDeltaIP.ForestCode
