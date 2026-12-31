import GeneralDeltaChallenges.ForestTraversal

/-! # Computable forest data on the input labels -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.ForestCode

open Finset Matrix Module Binary Function Cap Saturation
open ForestLift StarRepair StarCode
open scoped Classical

open GroupSFM GroupSFM.Machine Gain.Reading

variable {Ω : Type} {E : Env Ω} {N m r : Ω → ℕ}
    {H : ∀ i, Matrix (Fin (r i)) (Fin (N i)) ℤ}
    {a z : ∀ i, Fin (N i) → Fin (m i)} {v : ∀ i, Fin (m i)}
    {A : ∀ i, Fin 4 → Finset (Fin (m i))} {T : ∀ i, ForestLift.Tree (Fin (m i))}
    {P : ∀ i, Set (Fin (N i))} {e : ∀ i, Fin (N i)}

structure Known {Ω : Type} (E : Env Ω) {m : Ω → ℕ}
    (T : ∀ i, ForestLift.Tree (Fin (m i))) : Prop where
  up : SP E (fun i ↦ Path.labels (T i).up)
  ht : SP E (fun i ↦ Value.vec (m i) fun v ↦ .idx ((T i).ht v))
  paths : SP E (fun i ↦ Value.vec (m i) fun v ↦ .mask ((T i).P v).toFinset)
  liveMask : SP E (fun i ↦ .mask (live (T i)).toFinset)

def SectorCode : Prop :=
  ∀ {Ω : Type} {E : Env Ω} {N m r : Ω → ℕ} [∀ i, Nonempty (Fin (m i))]
    {H : ∀ i, Matrix (Fin (r i)) (Fin (N i)) ℤ}
    {a z : ∀ i, Fin (N i) → Fin (m i)}
    {A : ∀ i, Fin 4 → Finset (Fin (m i))},
    SP E (fun i ↦ pack (H i) (a i) (z i)) → (∀ j, SP E (fun i ↦ .mask (A i j))) →
    (∀ i, Pairwise fun j k ↦ Disjoint (A i j) (A i k)) →
    ∃ (T : ∀ i, ForestLift.Tree (Fin (m i))) (P : ∀ i, Set (Fin (N i))),
      Known E T ∧ SP E (fun i ↦ .mask (P i).toFinset) ∧
      ∀ i, Sector (a i) (z i) (A i) (T i) (P i)

end GroupOptimization.GeneralDeltaIP.ForestCode
