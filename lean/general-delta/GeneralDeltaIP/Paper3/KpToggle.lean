import GeneralDeltaIP.Paper3.KpToggleAnchors
import GeneralDeltaIP.Paper3.KpToggleOutcome

/-!
# Theorem 3.14, step 3. Simultaneous parity routing on a 2-connected core

Instead of sampling the territory moves, we choose noninterfering moves
by counting incoming diversions and greedily serving every request.
-/

noncomputable section

set_option autoImplicit false

namespace GroupOptimization.GeneralDeltaIP.Paper.S3

namespace Kp.Toggle

open Signed Routing Function
open Module (finrank)
open scoped Classical


/-- A single complete model witnessing large branch weight for every
high-order support. The signed graph is used only via its underlying graph. -/
theorem route (q : ℕ) : ∃ N : ℕ, ∀ {V I H : Type} [Fintype V] [Fintype I] [Fintype H]
    (G : Net V) (C : I → Set V) (w : H → V → ZMod 2),
    Full G C → N ≤ Fintype.card I → Connected G Set.univ → (∀ v, Connected G {v}ᶜ) →
    Fintype.card H ≤ 2^q → (∀ i, ¬Low G C (Function.support (w i)) N) →
    ∃ n, 2*q+5 ≤ n ∧ ∃ P : Fin n → Set V, Full G P ∧ (⋃ j, P j) = Set.univ ∧
      ∀ i, 4*q < {j | ∑ v ∈ (P j).toFinset, w i v ≠ 0}.ncard := by
  let r := 4*q+1
  let k := 2^q*r
  let m := 2*(k*(1+2*k))+1
  let t := k*m*3 + (2*q+5)
  let N := 2*(k*m) + t
  refine ⟨N,?_⟩
  intro V I H _ _ _ G C w full size c cut small high
  let A := (H × Fin r) × Fin m
  let T (a : A) := Function.support (w a.1.1)
  have count : Fintype.card (H × Fin r) ≤ k := by
    rw [Fintype.card_prod,Fintype.card_fin]
    exact Nat.mul_le_mul_right _ small
  have bound : Fintype.card A ≤ k*m := by
    unfold A
    rw [Fintype.card_prod,Fintype.card_fin]
    exact Nat.mul_le_mul_right _ count
  have enough : 2*Fintype.card A + t ≤ Fintype.card I := by unfold N at size; omega
  have hh (a : A) : ¬Low G C (T a) (Fintype.card A) :=
    fun h ↦ high a.1.1 (low_up (show Fintype.card A ≤ N by unfold N; omega) h)
  obtain ⟨D,hD,cover,marks⟩ :=
    marked_partition full c (show 0 < t by unfold t; omega) enough hh
  have space : Fintype.card (A × Fin 3) ≤ Fintype.card (Fin t) := by
    rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_fin]
    unfold t
    omega
  obtain ⟨P,hP,all,odd⟩ := simultaneous (w := w) c cut hD cover marks count
    (show 2*(k*(1+2*k)) < m from Nat.lt_succ_self _) space
  exact ⟨t,by unfold t; omega,P,hP,all,odd⟩

end Kp.Toggle

end GroupOptimization.GeneralDeltaIP.Paper.S3
