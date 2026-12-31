import GeneralDeltaChallenges.Localization

/-!
# The remaining single-node input for marked circuits

The original coordinates may be reoriented independently. The signed
tree interprets them in its own orientation. The trace coordinates
retain their given signs. Every incident side has value zero on
all nonnegative solutions private to that side in the region.
-/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Packing

open Matrix Finset GroupConstrainedIP Gain
open scoped Classical

variable {N n e b l : ℕ} (D : Arena N n e)

structure Layout (b l : ℕ) where
  S : SignedTree N b l
  valid : S.Valid
  home : Fin N → Fin b
  own : Owns S home
  ρ : Coordinates N l ≃ Fin n
  orig : D.π = ρ ∘ Sum.inl
  J : Finset (Coordinates N l)
  aux : ∀ i : Fin N, Sum.inl i ∉ J
  sign : Fin n → ℤ
  unit : ∀ a, |sign a| = 1
  fixed : ∀ j i, sign (ρ (.inr (j,i))) = 1
  read : ∀ u : Fin n → ℤ, D.E *ᵥ u = 0 ↔
    Joint S univ ((sign * u) ∘ ρ) ∧ ∀ a ∈ J, u (ρ a) = 0

namespace Layout

variable {D} (L : Layout D b l)

def trace (j : Fin l) (i : Fin 3) := L.ρ (.inr (j,i))

/-- Original coordinates in the chosen nodes and internal traces.
The link j itself is excluded. -/
def side (U : Finset (Fin b)) (j : Fin l) : Finset (Fin n) :=
  univ.filter fun a ↦ Sum.elim (fun i ↦ L.home i ∈ U)
    (fun z : Fin l × Fin 3 ↦ z.1 ≠ j ∧ L.S.tree.parent z.1 ∈ U) (L.ρ.symm a)

def Sink (R : Finset (Fin n)) (u : Fin b) : Prop :=
  ∀ j, L.S.incident u j → D.Quiet (R ∩ L.side (wing L.S u j) j)

end Layout

def Arena.Rule {G : Type} [AddCommGroup G] (label : (Fin N → ℤ) →+ G) : Prop :=
  ∀ u, D.Work univ u → (∀ i, u (D.π i) = 0 ∨ u (D.π i) = 1) →
    label (u ∘ D.π) = 0 → D.val u = 0

def TreeGates : Prop :=
  ∀ {N n e b l : ℕ} (D : Arena N n e) (L : Layout D b l),
    ∃ cut : Fin l → D.Gate,
      (∀ j, (cut j).L = L.side (L.S.tree.branch j) j ∧
        (cut j).R = L.side (L.S.tree.branch j)ᶜ j ∧ (cut j).σ = L.trace j) ∧
      ∀ R, D.Single (Set.range cut) R → ∃ u, L.Sink R u

/-- The centre may be any node of a valid pinned layout.
The disjoint packing limit, boundary size and group order are fixed. -/
def QuietPacking : Prop :=
  ∀ d C k s q p : ℕ, 0 < d → p.Prime → ∃ a : ℕ,
    ∀ {G : Type} [AddCommGroup G] [Fintype G], Fintype.card G ≤ q →
      p.Coprime (Fintype.card G) →
    ∀ {N n e b l : ℕ} (D : Arena N n e) (L : Layout D b l) (label : (Fin N → ℤ) →+ G),
      D.p = p → D.Rule label → D.Center d C →
      ∀ R B, D.Seal R B → B.card ≤ s → D.Cap R k →
      ∀ u, L.Sink R u → Packed (D.Item R) a

def LayoutPacking : Prop :=
  ∀ d C k q p : ℕ, 0 < d → p.Prime → ∃ a : ℕ,
    ∀ {G : Type} [AddCommGroup G] [Fintype G], Fintype.card G ≤ q →
      p.Coprime (Fintype.card G) →
    ∀ {N n e b l : ℕ} (D : Arena N n e) (_ : Layout D b l) (label : (Fin N → ℤ) →+ G),
      D.p = p → D.Rule label → D.Center d C → D.Cap univ k → Packed (D.Item univ) a

def QuietReduction : Prop := QuietPacking → LayoutPacking

def LayoutReduction : Prop := LayoutPacking → CenteredPacking

end GroupOptimization.GeneralDeltaIP.Packing
