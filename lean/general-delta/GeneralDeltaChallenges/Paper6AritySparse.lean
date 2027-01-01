import GeneralDeltaChallenges.Paper6AritySections

/-! # Discarding unlisted sites without assuming their public rows vanish -/

noncomputable section

set_option autoImplicit false

namespace GroupOptimization.GeneralDeltaIP.Paper.S6.Arity.Local

open Matrix Function Polyhedra Binary PortMinor
open Gain.Reading Stable.Clause
open GroupSFM GroupSFM.Machine GroupConstrainedIP
open scoped Classical

namespace Splice

variable {p t n m : ℕ}

def includeSites (f : Fin m ↪ Fin t) : Site m → Site t :=
  Fin.lastCases (Fin.last t) fun i ↦ (f i).castSucc

/-- The hypothesis only concerns values on private circuits, with no
condition on the other entries of any off-list public row. -/
def Supported (D : Raw p t n) (f : Fin m ↪ Fin t) :=
  ∀ x, PortSign.atom (dependencies (rat D.M)) x → (∃ e, x e = 1) →
    ∀ j ∉ Set.range f, (rat D.P *ᵥ x) j = 0

def select (D : Raw p t n) (f : Fin m ↪ Fin t) : Raw p m n :=
  ⟨D.M,D.P.submatrix f id⟩

variable {I Y : Type} {h m n d : I → ℕ}

def selectPanel (A : Panel Y t h m n) (f : ∀ i, Fin (d i) ↪ Fin (m i)) :
    Panel Y t h d n where
  block i := select (A.block i) (f i)
  labels i := A.labels i ∘ includeSites (f i)
  fixed := A.fixed

def SelectionCode : Prop :=
  ∀ {Ω : Type} {src : Ω → Value} {p m n d : Ω → ℕ}
    {B : ∀ i, Raw (p i) (m i) (n i)} {f : ∀ i, Fin (d i) ↪ Fin (m i)},
    BitData src (fun i ↦ (B i).data) →
    BitData src (fun i ↦ PathTest.points (f i)) →
    BitData src (fun i ↦ (select (B i) (f i)).data)

def SparseInput : Prop := SelectionCode ∧
  ∀ {I Y : Type} [Fintype I] [DecidableEq I] [Fintype Y]
    {t : ℕ} {h m n d : I → ℕ}
    (A : Panel Y t h m n) (f : ∀ i, Fin (d i) ↪ Fin (m i)),
    A.Ready → (∀ i, Supported (A.block i) (f i)) →
    (selectPanel A f).Ready ∧
    Display.space (selectPanel A f).matrix = Display.space A.matrix ∧
    ∀ x, (selectPanel A f).matrix *ᵥ x = 0 ↔ A.matrix *ᵥ x = 0

end Splice

end GroupOptimization.GeneralDeltaIP.Paper.S6.Arity.Local
