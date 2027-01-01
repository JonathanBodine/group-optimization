import Challenges.GroupConstrainedIP.Lemmas.TableData
import GeneralDeltaChallenges.Paper6Closure

/-! # Rational entries, step charges and closure (12.1–3) -/

set_option autoImplicit false
noncomputable section
namespace GroupOptimization.GeneralDeltaIP.Astra.Planar

open Matrix Polyhedra Finset ResiduePatterns GroupConstrainedIP Ports
open Paper.S6.Tables
open scoped Classical

variable {G : Type} [AddCommGroup G] {C : Set (Entry G)}

/-- Finite tables as sets of triples, also allowing the empty table. -/
structure Valid (C : Set (Entry G)) : Prop where
  finite : C.Finite
  plane : ∀ x ∈ C, x.q ∈ W
  single : Set.InjOn (fun x : Entry G ↦ (x.q,x.h)) C

def rows (T : Table G) := Set.range T.row

def Exchange (C : Set (Entry G)) : Prop :=
  ∀ x ∈ C, ∀ y ∈ C, ∃ (D : Changes G) (w : Fin D.n → ℚ),
    (∑ i, D.step i) = y.q - x.q ∧ (∑ i, D.label i) = y.h - x.h ∧
    (∑ i, w i) = y.c - x.c ∧
    (∀ i, D.step i ∈ UnitTransferOrZero ∧ ConformalTo (D.step i) (y.q - x.q)) ∧
    ∀ S : Finset (Fin D.n), ∃ p, ⟨x.q + ∑ i ∈ S, D.step i,
      x.h + ∑ i ∈ S, D.label i, p⟩ ∈ C ∧ p ≤ x.c + ∑ i ∈ S, w i

def Price (C : Set (Entry G)) (q : Triple) (p : ℚ) :=
  (∃ h, ⟨q,h,p⟩ ∈ C) ∧ ∀ x ∈ C, x.q = q → p ≤ x.c

def Shape (C : Set (Entry G)) : Prop :=
  (C.Nonempty → ∃ T : Table G, rows T = C ∧ T.Splitting) ∧
  (∃ l u, ∀ q, (∃ x ∈ C, x.q = q) ↔ Box l u q) ∧
  ∀ q a b, root a → root b → (a = b ∨ a ⬝ᵥ b = 1) →
    ∀ p r, Price C q p → Price C (q+a+b) r →
    ∃ s t, Price C (q+a) s ∧ Price C (q+b) t ∧ s + t ≤ p + r

def shift (z : Triple) (x : Entry G) : Entry G := ⟨x.q + z,x.h,x.c⟩
def tilt (f : Triple →+ ℚ) (c : ℚ) (x : Entry G) : Entry G := ⟨x.q,x.h,x.c + (f x.q + c)⟩

def lattice (C : Set (Entry G)) :=
  AddSubgroup.closure {z : Triple | ∃ x ∈ C, ∃ y ∈ C, z = x.q - y.q}

def offset (h : G) (x₀ : Entry G) (f : lattice C →+ G) (x : Entry G) : Entry G :=
  ⟨x.q,x.h + (h + if m : x.q - x₀.q ∈ lattice C then f ⟨x.q - x₀.q,m⟩ else 0),x.c⟩

def down (H : AddSubgroup G) (x : Entry G) : Entry H :=
  ⟨x.q,if m : x.h ∈ H then ⟨x.h,m⟩ else 0,x.c⟩

def Survives (C : Set (Entry G)) := Valid C ∧ Exchange C

def Operations (C : Set (Entry G)) : Prop :=
  (∀ l u, Survives {x ∈ C | Box l u x.q}) ∧
  (∀ z ∈ W, Survives (shift z '' C)) ∧
  (∀ f c, Survives (tilt f c '' C)) ∧
  (∀ h, ∀ x₀ ∈ C, ∀ f : lattice C →+ G, Survives (offset h x₀ f '' C)) ∧
  (∀ H : AddSubgroup G, (∀ x ∈ C, x.h ∈ H) → Survives (down H '' C))

/-- The dyadic scan counts arithmetic and comparisons on the given weights.
Eight additional scalar operations per row suffice to form a rational
linear combination of the three trace coordinates plus constant and cost. -/
def OneCutoff (C : Set (Entry G)) : Prop :=
  ∀ (f : Triple →+ ℚ) (c : ℚ) (T : ℚ), 0 < T →
    let w := fun x : Entry G ↦ (tilt f c x).c
    (∀ x ∈ C, 0 ≤ w x) → ∀ m : ℕ, C.ncard ≤ m →
    ∀ e : Fin C.ncard ≃ C,
    let z := scan (fun i ↦ w (e i)) T m
    let R := {x ∈ C | w x ≤ z.1}
    (∃ j ≤ m, z.1 = T / 2^j) ∧ z.2 + 8*C.ncard ≤ m*(2*m+11) ∧
    Survives R ∧ {x ∈ C | w x ≤ T / 2^m} ⊆ R ∧ R ⊆ {x ∈ C | w x ≤ T}

def ExchangeProperty : Prop :=
  ∀ {G : Type} [AddCommGroup G],
    (∀ T : Table G, TURealizable T → Exchange (rows T)) ∧
    ∀ C : Set (Entry G), Valid C → Exchange C → Shape C ∧ Operations C ∧ OneCutoff C

def Smoothing (C : Set (Entry G)) : Prop :=
  ∀ q a b, root a → root b → a+b ∈ UnitTransferOrZero →
    ∀ h k p r, ⟨q+a,h,p⟩ ∈ C → ⟨q+b,k,r⟩ ∈ C →
    ∃ h' k' p' r', ⟨q,h',p'⟩ ∈ C ∧ ⟨q+a+b,k',r'⟩ ∈ C ∧
      h'+k' = h+k ∧ p'+r' ≤ p+r

def tax (u : Triple) (x : Entry G) : Entry G :=
  ⟨x.q,x.h,x.c + (half u x.q : ℚ)⟩

def TwoTransfers : Prop :=
  (∀ u ∈ W, ∀ t ∈ W, 2 * half u t = ∑ i, |t i-u i| ∧
    half u t = max |t 0-u 0| (max |t 1-u 1| |t 2-u 2|)) ∧
  ∀ {G : Type} [AddCommGroup G] (C : Set (Entry G)), Valid C → Exchange C →
    Smoothing C ∧ ∀ u ∈ W, Survives (tax u '' C)

end GroupOptimization.GeneralDeltaIP.Astra.Planar
