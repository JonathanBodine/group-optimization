import GeneralDeltaChallenges.Paper6ArityBundle

/-! # Theorem 6.3, exact arity reduction and the componentwise spectrum -/

noncomputable section

set_option autoImplicit false

namespace GroupOptimization.GeneralDeltaIP.Paper.S6.Arity.Local

open Matrix Function Polyhedra Binary PortMinor
open Gain.Reading Stable.Clause
open GroupSFM GroupSFM.Machine GroupConstrainedIP
open scoped Classical

namespace Splice

variable {I Y : Type} [Fintype I] [DecidableEq I] [Fintype Y]
  {s t : ℕ} {h m n v : I → ℕ}
  (A : Panel Y t h m n) (R : ∀ i, Network (m i) (n i) (v i))
  (e : Fin t ⊕ Fresh R ≃ Fin s)
  (f : Col (Y := Y) R ≃ Physical n Y)

/-- The new matrix is displayed on exactly the old physical columns.
Only its private rows and public site set can change. -/
def output := (expanded (blocks A R e) (native (fixed A R e))).submatrix id f.symm

/-- The signed catalogue uses all three cyclic differences in a rank-two
wing. Inactive coordinates supply only duplicates or zero columns. -/
structure Correct : Prop where
  distinct : ∀ i, Injective (site ∘ assign A R e i)
  good : ∀ w, (blocks A R e w).Good
  privateTU : (privateMat (blocks A R e) Y).IsTotallyUnimodular
  coherent : ∀ z, Circuits.Circuit (Circuits.null (privateMat (blocks A R e) Y)) z →
    ∃ a, (∀ j, z j ≠ 0 → PortMinor.own j = a) ∧
      let val := readingMat (blocks A R e) (native (fixed A R e)) *ᵥ (fun j ↦ (z j : ℚ))
      match a with
      | .inl d => PortMinor.permits (Set.range (trio (blocks A R e d).u (blocks A R e d).v)) val
      | .inr y => PortMinor.permits {(native (fixed A R e)).col y} val
  simple : ∀ a, Gain.Reading.Simple (graphCol A R e a)
  integral : ∀ i j, ∃ z : ℤ, output A R e f i j = z
  full : LinearIndependent ℚ (output A R e f).row
  rows : Display.space (output A R e f) = Display.space A.matrix
  kernel : ∀ z, output A R e f *ᵥ z = 0 ↔ A.matrix *ᵥ z = 0
  spectrum : ∀ {b c : ℕ} (g : Fin b ≃ LinkCol n Y)
    (C : Fin c → Finset (Fin s)) (p : Fin c → ℕ),
    Signed.Components (graph A R e g) C →
    (∀ j, Signed.Maximum (graph A R e g) (C j) (p j)) →
      Cap.spectrum (Display.space A.matrix) =
        Signed.powers (∑ j, (p j - Signed.eta (graph A R e g) (C j) (p j)))

/-- Numbering the new sites and catalogue columns is arbitrary. The
map of the physical labels, in contrast, is prescribed by the output
block lists and is the identity on each native column. -/
def Simultaneous : Prop :=
  ∀ {I Y : Type} [Fintype I] [DecidableEq I] [Fintype Y]
    {t : ℕ} {h m n v : I → ℕ}
    (A : Panel Y t h m n) (R : ∀ i, Network (m i) (n i) (v i)),
    A.Ready → (∀ i, (R i).Replaces (A.block i)) →
    ∃ f : Col (Y := Y) R ≃ Physical n Y, (⇑f = physical R) ∧
      ∀ {s : ℕ} (e : Fin t ⊕ Fresh R ≃ Fin s), Correct A R e f

end Splice

end GroupOptimization.GeneralDeltaIP.Paper.S6.Arity.Local
