import GeneralDeltaChallenges.PathSlots

/-! # Enumerating all arrays whose number of entries is fixed -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.PathSlots

open Finset Matrix Module Function
open GroupSFM GroupSFM.Machine GroupConstrainedIP PathCube PathTest BinaryCode PathMarks
open scoped Classical

def Roster : Prop :=
  ∀ (I : Type) [Fintype I], ∃ e : ∀ n, Fin (n ^ Fintype.card I) ≃ (I → Fin n),
    ∀ {Ω : Type} {E : Env Ω} {n : Ω → ℕ} {j : ∀ i, Fin (n i ^ Fintype.card I)},
      SP E (fun i ↦ .idx (n i)) →
      SP E (fun i ↦ .idx (j i).val) →
      ∀ a, SP E (fun i ↦ .idx (e (n i) (j i) a).val)

def Power : Prop :=
  ∀ (a : ℕ) {Ω : Type} {E : Env Ω} {n : Ω → ℕ},
    SP E (fun i ↦ .idx (n i)) → SP E (fun i ↦ .idx (n i ^ a))

end GroupOptimization.GeneralDeltaIP.PathSlots
