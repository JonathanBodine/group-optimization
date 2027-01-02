module

public import Challenges.DeltaModularIP.Defs

/-!
# Binary layers, layouts and graphic structure (Sections 5–9)

Layers, layouts, elementary vectors and graphic amalgams use the conventions
of the fixed-Δ definitions in `Flags`, `Width` and `Pair`.
-/

@[expose] public section

noncomputable section

namespace GroupOptimization.DeltaModularIP

open Module Function
open scoped Classical

variable {E X Θ K : Type} [Field K]

/-- Definition 5.1 (Layers). Between two successive prefixes A ⊆ B, pin A to zero and
retain the new part. -/
def layer (V : BinarySpace E) (A B : Set E) : BinarySpace ↥(B \ A) :=
  proj (V ⊓ LinearMap.ker (read (ZMod 2) (Subtype.val : A → E))) (B \ A)

/-- Definition 5.1 (Layers). The nonregular layers among the first k successive differences. -/
def nonregularLayers (V : BinarySpace E) (F : ℕ → Set E) (k : ℕ) : Finset ℕ :=
  (Finset.range k).filter fun i ↦ ¬ Regular (layer V (F i) (F (i + 1)))

/-- Definition 5.1 (Layers). For finite E, the maximum number of nonregular layers over all
ordered partitions. Increasing prefixes from ∅ to E specify the partition, with equal successive
prefixes allowing empty parts. -/
def layers (V : BinarySpace E) : ℕ :=
  sSup {t | ∃ (k : ℕ) (F : ℕ → Set E), 1 ≤ k ∧ Monotone F ∧ F 0 = ∅ ∧ F k = Set.univ ∧
    (nonregularLayers V F k).card = t}

/-- Section 5.3. The 2-adic spread is the largest valuation after normalization, since the
normalized minors have gcd one. -/
def spread [Fintype E] (L : RationalSpace E) : ℕ := sSup (padicValNat 2 '' spectrum L)

/-- Lemma 2.5 (Projections, sections and reduction modulo a prime) and Lemma 5.4 (Drop inequality).
The drop η_L(S) is the rational projection rank minus the binary projection rank. Taking this
difference in ℤ makes its nonnegativity a substantive assertion. -/
def rankDrop (L : RationalSpace E) (S : Set E) : ℤ :=
  (finrank ℚ (proj L S) : ℤ) - finrank (ZMod 2) (proj (bin L) S)

/-- Theorem 5.6 (Sharp layer bound), proof of the lower bound (`arith-dist.tex`, lines 255–260).
The seven nonzero binary columns of the Fano plane are ordered here as the three unit vectors,
their three pair sums and their total sum. -/
def fano : BinarySpace (Fin 7) :=
  let u (i : Fin 3) : (Fin 3 → ZMod 2) →ₗ[ZMod 2] ZMod 2 := LinearMap.proj i
  LinearMap.range (LinearMap.pi ![u 0, u 1, u 2, u 0 + u 1, u 1 + u 2, u 0 + u 2, u 0 + u 1 + u 2])

/-- Proposition 6.1 (Sums). The projection on this ordered triple is the even plane. -/
def Triangle (V : BinarySpace E) (S : Fin 3 → E) : Prop :=
  Injective S ∧ ∀ a b c : ZMod 2,
    (∃ x ∈ V, x (S 0) = a ∧ x (S 1) = b ∧ x (S 2) = c) ↔ c = a + b

/-- Lemma 6.2 (Attaching regular pieces). The even-weight space on X. -/
def evenSpace (X : Type) [Fintype X] : BinarySpace X :=
  LinearMap.ker (∑ i : X, (LinearMap.proj i : (X → ZMod 2) →ₗ[ZMod 2] ZMod 2))

/-- Section 6.2. A rooted binary layout of width at most w. Rooting at a subdivided edge gives the
subcubic convention. Empty leaves allow restriction. -/
inductive Layout [Finite E] (U : Submodule K (E → K)) (w : ℕ) : Set E → Prop where
  | leaf {S : Set E} (small : Nat.card S ≤ 1) (order : conn U S ≤ w) : Layout U w S
  | fork {S T : Set E} (disjoint : Disjoint S T) (left : Layout U w S) (right : Layout U w T)
      (order : conn U (S ∪ T) ≤ w) : Layout U w (S ∪ T)

/-- Section 6.2. Branch-width counts connectivity itself, with no extra one. -/
def branchWidth [Finite E] (U : Submodule K (E → K)) : ℕ :=
  sInf {w | Layout U w Set.univ}

/-- Section 6.4. A nonzero vector with inclusion-minimal nonempty support. -/
def Elementary (U : Submodule K (E → K)) (x : E → K) : Prop :=
  x ∈ U ∧ x ≠ 0 ∧ ∀ y ∈ U, y ≠ 0 → support y ⊆ support x → support x ⊆ support y

/-- Section 6.4 and Appendices B.4, C.3 and D. Projection to a coordinate basis identifies the
space with all assignments on the selected coordinates. -/
abbrev IsCoordinateBasis (T : Submodule K (E → K)) (B : Set E) : Prop :=
  Bijective (fun x : T ↦ fun i : B ↦ x.val i)

/-- Section 6.5. Every separation has order at least two unless a shore is smaller. -/
def ThreeConnected (V : BinarySpace E) : Prop :=
  4 ≤ Nat.card E ∧ ∀ S : Set E, min 2 (min S.ncard Sᶜ.ncard) ≤ conn V S

/-- Section 6.5. In addition, an order-two separation has a shore of size at most three. -/
def InternallyFourConnected (V : BinarySpace E) : Prop :=
  ThreeConnected V ∧ ∀ S : Set E, 4 ≤ S.ncard → 4 ≤ Sᶜ.ncard → 3 ≤ conn V S

/-- Definition 6.9(1) (Graphic amalgams, frames and compressions). Linear map into the even-weight
space with the pair bound on elementary vectors. Values off the domain U are immaterial. -/
def PairMap [Fintype Θ] (U : BinarySpace E) (f : (E → ZMod 2) →ₗ[ZMod 2] (Θ → ZMod 2)) :
    Prop :=
  (∀ x ∈ U, ∑ v, f x v = 0) ∧ ∀ x, Elementary U x → Nat.card (support (f x)) ≤ 2

/-- Definition 6.9(1) (Graphic amalgams, frames and compressions). The spaces on the two shores
are extended by zero. The amalgam imposes equality of their public readings. -/
def GraphicAmalgam (V : BinarySpace E) (S : Set E) : Prop :=
  ∃ (Θ : Type) (_ : Fintype Θ) (A B : BinarySpace E)
    (f g : (E → ZMod 2) →ₗ[ZMod 2] (Θ → ZMod 2)),
    (∀ x ∈ A, support x ⊆ S) ∧ (∀ y ∈ B, support y ⊆ Sᶜ) ∧ PairMap A f ∧ PairMap B g ∧
      ∀ z, z ∈ V ↔ ∃ x ∈ A, ∃ y ∈ B, z = x + y ∧ f x = g y

/-- Definition 6.9(2) (Graphic amalgams, frames and compressions). Each column has even public
part and private coordinates only in its cell. Choose bases of the private spaces to number
their coordinates. -/
structure GraphicFrame (E Θ C : Type) [Fintype Θ] where
  cell : E → C
  onto : Surjective cell
  dim : C → ℕ
  column : E → (Θ → ZMod 2) × (∀ c, Fin (dim c) → ZMod 2)
  even : ∀ e, ∑ u, (column e).1 u = 0
  privatePart : ∀ e c, cell e ≠ c → (column e).2 c = 0

/-- Definition 6.9(2) (Graphic amalgams, frames and compressions). Evaluate linear forms on the
columns. Forms on the even-weight space may equivalently be extended to all public coordinates. -/
def GraphicFrame.Represents {C : Type} [Fintype Θ] (F : GraphicFrame E Θ C)
    (V : BinarySpace E) : Prop :=
  ∀ y, y ∈ V ↔ ∃ f : ((Θ → ZMod 2) × (∀ c, Fin (F.dim c) → ZMod 2)) →ₗ[ZMod 2] ZMod 2,
    ∀ e, y e = f (F.column e)

/-- Definition 6.9(2) (Graphic amalgams, frames and compressions). In each cell, sums with zero
private part have public support inside one fixed set of at most three vertices. -/
def GraphicFrame.SmallCells {C : Type} [Fintype Θ] (F : GraphicFrame E Θ C) : Prop :=
  ∀ c, ∃ T : Set Θ, T.ncard ≤ 3 ∧ ∀ Y : Finset E, (∀ e ∈ Y, F.cell e = c) →
    (∑ e ∈ Y, F.column e).2 = 0 → support (∑ e ∈ Y, F.column e).1 ⊆ T

/-- Definition 6.9(3) (Graphic amalgams, frames and compressions). A device relates a pair of bits
to its physical coordinates, with every input attainable before pinning. -/
structure Device (X : Type) where
  rel : Submodule (ZMod 2) ((Fin 2 → ZMod 2) × (X → ZMod 2))
  total : ∀ z, ∃ x, (z, x) ∈ rel

/-- Definition 6.9(3) (Graphic amalgams, frames and compressions). A nonzero form is a mark if
some zero pins leave exactly its kernel as the attainable inputs. -/
def Device.marks (D : Device X) : Set ((Fin 2 → ZMod 2) →ₗ[ZMod 2] ZMod 2) :=
  {j | j ≠ 0 ∧ ∃ pins : Set X, ∀ z, j z = 0 ↔ ∃ x, (z, x) ∈ D.rel ∧ ∀ e ∈ pins, x e = 0}

/-- Definition 6.9(3) (Graphic amalgams, frames and compressions). The tag `none`
denotes untouched coordinates. The bijection numbers these and all device marks in the
compressed ground set X. -/
structure Compression (E X : Type) where
  count : ℕ
  tag : E → Option (Fin count)
  device : ∀ i, Device {e // tag e = some i}
  coord : ({e // tag e = none} ⊕ (Σ i, ↥(device i).marks)) ≃ X

/-- Definition 6.9(3) (Graphic amalgams, frames and compressions). Marks must be consistent on
each device. Expanding a compressed word with compatible input bits must give exactly V. -/
def Compression.Realizes (D : Compression E X) (V : BinarySpace E) (W : BinarySpace X) : Prop :=
  (∀ y ∈ W, ∀ i, ∃ z, ∀ j : (D.device i).marks, y (D.coord (.inr ⟨i, j⟩)) = j.val z) ∧
  ∀ x, x ∈ V ↔ ∃ y ∈ W,
    (∀ e, y (D.coord (.inl e)) = x e.val) ∧
    ∀ i, ∃ z, (z, fun e ↦ x e.val) ∈ (D.device i).rel ∧
      ∀ j : (D.device i).marks, y (D.coord (.inr ⟨i, j⟩)) = j.val z

namespace Disk

variable {E K : Type} [Field K]

/-- Lemma 8.6. Only the indicated pins are imposed, without dropping coordinates. -/
def pins (V : Submodule K (E → K)) (Y : Set E) :=
  V ⊓ LinearMap.ker (read K (Subtype.val : Y → E))

end Disk

/-- Appendix B.4. Pinning Y gives the section X⟨Y⟩ in the original coordinates. -/
def pin {I : Type} (X : BinarySpace I) (Y : Set I) : BinarySpace I := Disk.pins X Y

/-- Section 7, conventions. Take one copy of each edge of the complete graph. -/
abbrev CliqueEdge (n : ℕ) := {e : Fin n × Fin n // e.1 < e.2}

/-- Section 7.5. A grid with n unit squares and n + 1 vertices along each side. The two summands
list horizontal and vertical edges, respectively. -/
abbrev GridEdge (n : ℕ) := (Fin n × Fin (n + 1)) ⊕ (Fin (n + 1) × Fin n)

/-- Lemma D.25. A grid with k unit squares per side has k + 1 vertices per side. -/
abbrev GridVertex (k : ℕ) := Fin (k + 1) × Fin (k + 1)

/-- Sections 8–9 use binary coordinates unless a field is specified. -/
abbrev Bits (I : Type) := I → ZMod 2

namespace Reduction

variable {E : Type}

/-- B.5, equation (B.2). Rank of the columns of X, computed on the projection. -/
def r (V : BinarySpace E) (X : Set E) := finrank (ZMod 2) (proj V X)

end Reduction

namespace Cliques

variable {U : Type}

/-- Section 7.3. Adjacency of two sets of vertices. -/
def Adjacent (H : SimpleGraph U) (A B : Set U) : Prop :=
  ∃ u ∈ A, ∃ v ∈ B, H.Adj u v

end Cliques

end GroupOptimization.DeltaModularIP
