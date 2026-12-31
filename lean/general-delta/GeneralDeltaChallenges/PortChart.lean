import GeneralDeltaChallenges.PortReader
import GeneralDeltaChallenges.PortConnected
import GeneralDeltaChallenges.PortRows

/-! # Binary charts on a private block with two padded channels -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.PortChart

open Finset Matrix Module Function
open Binary PortMinor PortSign Saturation PortMap
open scoped Classical

variable {E : Type} {r : ℕ} {Q P : Submodule ℚ (E → ℚ)}

abbrev Bin := ZMod 2
abbrev Space (E : Type) := Submodule Bin (E → Bin)

structure Table (E : Type) (r : ℕ) (K : Type) where
  T : Matrix (Fin r) E K
  a : E → K
  b : E → K

namespace Table

variable {K : Type}

def mat (A : Table E r K) : Matrix (Fin (r+2)) E K :=
  Matrix.of (Fin.cons A.a (Fin.cons A.b A.T))

def extended [Zero K] [One K] (A : Table E r K) : Matrix (Fin (r+2)) (E ⊕ Fin 3) K :=
  A.mat.fromCols (Matrix.of (Fin.cons ![1,0,1] (Fin.cons ![0,1,1] (fun _ : Fin r ↦ 0))))

def valid (A : Table E r Bin) :=
  (∃ J : Fin r → E, A.T.submatrix id J = 1 ∧ (∀ i, A.a (J i) = 0) ∧ ∀ i, A.b (J i) = 0) ∧
    (A.a = 0 → A.b = 0) ∧ (A.a = A.b → A.b = 0)

def reduce (A : Table E r ℤ) : Table E r Bin :=
  ⟨A.T.map (Int.castRingHom Bin),fun j ↦ (A.a j : Bin),fun j ↦ (A.b j : Bin)⟩

def alter (A : Table E r ℤ) (X : Set E) : Table E r ℤ :=
  ⟨Matrix.of fun i j ↦ if j ∈ X then -A.T i j else A.T i j,
    fun j ↦ if j ∈ X then -A.a j else A.a j,
    fun j ↦ if j ∈ X then -A.b j else A.b j⟩

def spans (A : Table E r Bin) (U V : Space E) :=
  Submodule.span Bin (Set.range A.T.row) = U ∧ Submodule.span Bin (Set.range A.mat.row) = V

def lifts (A : Table E r ℤ) (Q P : Submodule ℚ (E → ℚ)) :=
  Cap.rowSpace A.T = Q ∧ Cap.rowSpace A.mat = P

def proper [Fintype E] (A : Table E r ℤ) :=
  Given A.T A.a A.b (0 : Fin 0 → ℚ) 0 ∧ linked (dual (Cap.rowSpace A.T))

def signed (A : Table E r ℤ) := A.extended.IsTotallyUnimodular

end Table

variable [Fintype E]

def cleanPair (Q P : Submodule ℚ (E → ℚ)) :=
  Q ≤ P ∧ Cap.rho Q = 1 ∧ Cap.rho P = 1 ∧ linked (dual Q)

def SignChoice : Prop :=
  ∀ {E : Type} [Fintype E] {r : ℕ} (A : Table E r ℤ) (Q P : Submodule ℚ (E → ℚ)),
    A.signed → cleanPair Q P → A.reduce.spans (modTwo Q) (modTwo P) →
    ∃ X, Matches X (Cap.rowSpace A.T) Q ∧ Matches X (Cap.rowSpace A.mat) P

def ApplySigns : Prop :=
  ∀ {E : Type} [Fintype E] {r : ℕ} (A : Table E r ℤ) (Q P : Submodule ℚ (E → ℚ))
    (X : Set E), A.signed → Matches X (Cap.rowSpace A.T) Q → Matches X (Cap.rowSpace A.mat) P →
      (A.alter X).signed ∧ (A.alter X).lifts Q P ∧ (A.alter X).reduce = A.reduce

def Full : Prop :=
  ∀ {E : Type} [Fintype E] {r : ℕ} (A : Table E r ℤ),
    A.signed → A.reduce.valid → linked (dual (Cap.rowSpace A.T)) → A.proper

def Realize : Prop :=
  ∀ {E : Type} [Fintype E] {r : ℕ} (A : Table E r ℤ) (Q P : Submodule ℚ (E → ℚ)),
    A.signed → A.reduce.valid → cleanPair Q P → A.reduce.spans (modTwo Q) (modTwo P) →
    ∃ B : Board E r, B.Valid ∧ spanRows ℚ B.T = Q ∧ spanRows ℚ (twin B.T B.a B.b) = P

end GroupOptimization.GeneralDeltaIP.PortChart
