import GeneralDeltaChallenges.AstraBoundary

/-! # Claim E.B. A TU matrix for the binary row join, on the given physical labels. -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Astra.Approx.Boundary

open Matrix Polyhedra IP GroupConstrainedIP GroupSFM GroupSFM.Machine
open scoped Classical

open Binary Replication Module

variable {X Y I : Type} {m n r s k : ℕ}

/-- A padded input table. The rows of T are read modulo two along f, and
the remaining coordinates are free unit rows. This encoding uses only
matrix entries, the coordinate labels, and fixed zero and identity blocks. -/
def pad (f : I → Fin n) (T : Matrix (Fin r) I ℤ) :
    Matrix (Fin (r+n)) (Fin n) (ZMod 2) :=
  Matrix.of (Fin.append (fun i j ↦ if h : j ∈ Set.range f then (T i h.choose : ZMod 2) else 0)
    (fun j ↦ if j ∈ Set.range f then 0 else Pi.single j 1))

def west (e : Fin m ≃ X ⊕ Y) (k : ℕ) : X ⊕ Fin k → Fin (m+k) :=
  Sum.elim (fun x ↦ (e.symm (.inl x)).castAdd k) (Fin.natAdd m)

def east (e : Fin m ≃ X ⊕ Y) (k : ℕ) : Y ⊕ Fin k → Fin (m+k) :=
  Sum.elim (fun y ↦ (e.symm (.inr y)).castAdd k) (Fin.natAdd m)

def data (e : Fin m ≃ X ⊕ Y) (T : Matrix (Fin r) (X ⊕ Fin k) ℤ)
    (S : Matrix (Fin s) (Y ⊕ Fin k) ℤ) :=
  Value.pair (.pair (.idx 1) (.rat 1)) (.pair (.idx m) (.pair (.idx (m+k))
    (.pair (BinaryCode.matrix (pad (west e k) T)) (BinaryCode.matrix (pad (east e k) S)))))

def admissible (U : Space (X ⊕ Fin k)) (V : Space (Y ⊕ Fin k)) :=
  k = 0 ∨ k = 1 ∨ ∃ h : k = 3,
    (∀ u ∈ U, PortChart.even (u ∘ Sum.inr ∘ Fin.cast h.symm)) ∧
    (∀ v ∈ V, PortChart.even (v ∘ Sum.inr ∘ Fin.cast h.symm))

/-- The even case allows smaller images on either side. No injectivity
hypothesis on the projection to the physical labels is needed. -/
def TUJoin : Prop :=
  ∃ (q : ICode) (d b : ℕ),
    ∀ {X Y : Type} [Fintype X] [Fintype Y] {m r s k : ℕ}
      (e : Fin m ≃ X ⊕ Y) (T : Matrix (Fin r) (X ⊕ Fin k) ℤ)
      (S : Matrix (Fin s) (Y ⊕ Fin k) ℤ),
      T.IsTotallyUnimodular → S.IsTotallyUnimodular →
      admissible (rowSpace T) (rowSpace S) →
      Runs q d b (m+k+r+s) (data e T S) fun z ↦
        ∃ (a : ℕ) (R : Polyhedra.Mat ℤ a m), z = .integerMatrix R ∧
          SignTable.Realizes (copies (join (rowSpace T) (rowSpace S)) e) R

end GroupOptimization.GeneralDeltaIP.Astra.Approx.Boundary
