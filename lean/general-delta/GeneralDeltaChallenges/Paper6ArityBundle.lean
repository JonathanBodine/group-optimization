import GeneralDeltaChallenges.Paper6ArityLabels

/-! # The output public sites, compact signed graph, and expanded data -/

noncomputable section

set_option autoImplicit false

namespace GroupOptimization.GeneralDeltaIP.Paper.S6.Arity.Local

open Matrix Function Polyhedra Binary PortMinor
open Gain.Reading Stable.Clause
open GroupSFM GroupSFM.Machine GroupConstrainedIP
open scoped Classical

namespace Splice

variable {s t w r : ℕ}

/-- Missing channels are padded with zero. -/
def channel (U : Wing w r) (k : ℕ) : Fin r → ℤ :=
  if hk : k < U.d then U.A ⟨k,hk⟩ else 0

def edge (U : Wing w r) (b : Fin (w+1) → Flag s) (k : ℕ) : Fin s → ℤ :=
  if hk : k < U.d then
    let j : Fin U.d := ⟨k,hk⟩
    link (b (U.sites j.castSucc)) (b (U.sites j.succ))
  else 0

def part (U : Wing w r) (b : Fin (w+1) → Flag s) : Part (Fin r) U.p s :=
  ⟨U.T,channel U 0,channel U 1,
    fun j ↦ (edge U b 0 j : ℚ),fun j ↦ (edge U b 1 j : ℚ)⟩

def triangle (U : Wing w r) (b : Fin (w+1) → Flag s) : Fin 3 → Fin s → ℤ :=
  ![edge U b 0, edge U b 1, edge U b 0 + edge U b 1]

variable {I Y : Type} {h m n v : I → ℕ}
  (A : Panel Y t h m n) (R : ∀ i, Network (m i) (n i) (v i))

abbrev Fresh := Σ i, {j : Fin (v i+1) // j ∉ Set.range (R i).original}

abbrev Bundle (n : I → ℕ) := Σ i, Fin (n i)

def wing (w : Bundle n) := (R w.1).piece w.2

abbrev LocalCol (w : Bundle n) := Fin ((R w.1).size w.2)

abbrev Col := (Σ w, LocalCol R w) ⊕ Y

abbrev LinkCol (n : I → ℕ) (Y : Type) := (Bundle n × Fin 3) ⊕ Y

def physical : Col (Y := Y) R → Physical n Y :=
  Sum.map (fun z ↦ ⟨z.1.1,(R z.1.1).label z.1.2 z.2⟩) id

variable (e : Fin t ⊕ Fresh R ≃ Fin s)

def assign (i : I) (j : Fin (v i+1)) : Flag s :=
  if h : j ∈ Set.range (R i).original then
    lift (e ∘ Sum.inl) (A.labels i (Classical.choose h))
  else some (e (.inr ⟨i,j,h⟩),true)

def blocks : Parts (LocalCol R) (fun w ↦ (wing R w).p) s :=
  fun w ↦ part (wing R w) (assign A R e w.1)

def fixed (y : Y) : Flag s × Flag s :=
  Prod.map (lift (e ∘ Sum.inl)) (lift (e ∘ Sum.inl)) (A.fixed y)

def graphCol : LinkCol n Y → Fin s → ℤ :=
  Sum.elim (fun z ↦ triangle (wing R z.1) (assign A R e z.1.1) z.2)
    (fun y ↦ link (fixed A R e y).1 (fixed A R e y).2)

def graph {b : ℕ} (f : Fin b ≃ LinkCol n Y) : Mat ℤ b s :=
  Matrix.of (graphCol A R e ∘ f)

end Splice

end GroupOptimization.GeneralDeltaIP.Paper.S6.Arity.Local
