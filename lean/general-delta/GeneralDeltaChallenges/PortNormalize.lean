import GeneralDeltaChallenges.PortChart

/-! # Signing a binary table while fixing the triangular ports -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.PortChart

open Finset Matrix Module Function
open Binary PortMinor PortSign Saturation PortMap
open scoped Classical

variable {E : Type} {r : ℕ} {Q P : Submodule ℚ (E → ℚ)}

def supported (A : Table E r Bin) := Regular (Submodule.span Bin (Set.range A.extended.row))

def Lift : Prop :=
  ∀ {E : Type} [Fintype E] {r : ℕ} (A : Table E r Bin),
    A.valid → supported A → ∃ T : Matrix (Fin (r+2)) (E ⊕ Fin 3) ℤ,
      T.IsTotallyUnimodular ∧ T.map (Int.castRingHom Bin) = A.extended

/-- Normalize the two channel rows using their signs at the sum port.
The axis columns can then be flipped independently. -/
def normalize (T : Matrix (Fin (r+2)) (E ⊕ Fin 3) ℤ) : Table E r ℤ :=
  ⟨T.submatrix (fun i ↦ i.succ.succ) Sum.inl,
    fun j ↦ T 0 (.inr 2) * T 0 (.inl j),
    fun j ↦ T 1 (.inr 2) * T 1 (.inl j)⟩

def Normalize : Prop :=
  ∀ {E : Type} [Fintype E] {r : ℕ} (A : Table E r Bin)
    (T : Matrix (Fin (r+2)) (E ⊕ Fin 3) ℤ), T.IsTotallyUnimodular →
    T.map (Int.castRingHom Bin) = A.extended → (normalize T).signed ∧ (normalize T).reduce = A

def Obtain : Prop :=
  ∀ {E : Type} [Fintype E] {r : ℕ} (A : Table E r Bin) (Q P : Submodule ℚ (E → ℚ)),
    A.valid → supported A → cleanPair Q P → A.spans (modTwo Q) (modTwo P) →
    ∃ B : Board E r, B.Valid ∧ spanRows ℚ B.T = Q ∧ spanRows ℚ (twin B.T B.a B.b) = P

end GroupOptimization.GeneralDeltaIP.PortChart
