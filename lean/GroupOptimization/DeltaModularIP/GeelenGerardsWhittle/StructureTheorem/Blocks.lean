import GroupOptimization.DeltaModularIP.GeelenGerardsWhittle.StructureTheorem.OmitBoth

noncomputable section

/- The argument follows GGW (2007), Theorems 1.1 and 2.2.
All contractions are given by setting coordinates to zero. A restriction
can retain discarded positions as loops, or as free coordinates in the
dual. The two exclusions below are expressed by equality of projection
ranks with a binary representation of the grid.

The reduction to fully linked sets comes first. The density estimate
and the extraction of bundles give the inputs for the linking argument.
The last two steps are the selection of skew circuits and the density
contradiction from the two possible types of incidences. -/

namespace GroupOptimization.DeltaModularIP.Shared.geelenGerardsWhittle_aux_GGW

open Binary Module Function
open scoped Classical

variable {𝕜 : Type} [Field 𝕜]

open Finset Matrix
open Grid (FullyLinked)

section

variable [Fintype 𝕜]

theorem density : Density 𝕜 := by
  intro n hn
  obtain ⟨c,bound⟩ := growthBound (𝕜 := 𝕜) n hn 1 le_rfl
  refine ⟨Fintype.card 𝕜 ^ 1 + flatCost 𝕜 2 * c, by have := Fintype.card_pos (α := 𝕜); simp only [pow_one]; omega,?_⟩
  intro E _ U excluded F
  have h := Averaging.flat_density (n := n) (c := c) bound excluded (flat_hull U F)
  rw [rank_hull] at h
  exact (pts_mono U (sub_hull U F)).trans h

end

/- GGW (2007), Theorem 3.5. Use complementary hyperplanes to
select short circuits in restrictions of the dual. -/

theorem mem_center_iff {E : Type} {U : Space 𝕜 E} {S : Set E} {x : E → 𝕜} :
    x ∈ center U S ↔ x ∈ U ∧ ∀ i ∈ S, x i = 0 :=
  ⟨fun h ↦ ⟨h.1,fun i hi ↦ congrFun (LinearMap.mem_ker.mp h.2) ⟨i,hi⟩⟩,
    fun h ↦ ⟨h.1,LinearMap.mem_ker.mpr (funext fun i ↦ h.2 i i.property)⟩⟩

open Grid (FullyLinked)

section

variable [Fintype 𝕜]

variable {E : Type}

/-- A cocircuit of the restriction to a flat, specified by its complementary hyperplane. -/
structure Cocut (U : Space 𝕜 E) (F C : Set E) : Prop where
  sub : C ⊆ F
  flat : Flat U (F \ C)
  rank : rk U (F \ C) + 1 = rk U F

def activeOn (F : Set E) (x : E → 𝕜) := {i ∈ F | x i ≠ 0}

def Heavy (U : Space 𝕜 E) (F : Set E) (k : ℕ) : Prop :=
  ∀ C, Cocut U F C → rk U F < k * rk U C

def Lightest (U : Space 𝕜 E) (F C D : Set E) : Prop :=
  Cocut U F C ∧ ∀ B, Cocut U F B → (D ∩ C).ncard ≤ (D ∩ B).ncard

def CoSupport (𝕜 : Type) [Field 𝕜] [Fintype 𝕜] : Prop :=
  ∀ {E : Type} [Fintype E] (U : Space 𝕜 E) (F : Set E), Flat U F →
    (0 < rk U F → ∃ C, Cocut U F C) ∧
    (∀ C, Cocut U F C → ∃ x ∈ U, activeOn F x = C) ∧
    (∀ x ∈ U, (activeOn F x).Nonempty → ∃ C ⊆ activeOn F x, Cocut U F C)

def CoRestriction (𝕜 : Type) [Field 𝕜] [Fintype 𝕜] : Prop :=
  ∀ {E : Type} [Fintype E] (U : Space 𝕜 E) (F C D : Set E), Flat U F →
    Lightest U F C D → ∀ B, Cocut U (F \ C) B → (D ∩ C).ncard ≤ Fintype.card 𝕜 * (D ∩ B).ncard

def CoLayer (𝕜 : Type) [Field 𝕜] [Fintype 𝕜] : Prop :=
  ∀ (n a k : ℕ), 4 ≤ n → 2 ≤ k →
    ∀ {E : Type} [Fintype E] (U : Space 𝕜 E) (F : Set E),
      OmitBoth n U → Flat U F → pts U F ≤ a * rk U F →
      0 < rk U F → Heavy U F k →
      ∃ (J H : Set E), J ⊆ H ∧ Layer (center U J) H F ∧ Heavy (center U J) H k ∧
        rk U F ≤ k * (1 + 2 ^ (Fintype.card 𝕜*a*k) * rk (center U J) H)

def SmallCocircuit (𝕜 : Type) [Field 𝕜] [Fintype 𝕜] : Prop :=
  ∀ n k : ℕ, 4 ≤ n → 2 ≤ k → ∃ r : ℕ,
    ∀ {E : Type} [Fintype E] (U : Space 𝕜 E) (F : Set E),
      OmitBoth n U → Flat U F → r ≤ rk U F →
      ∃ C, Cocut U F C ∧ k * rk U C ≤ rk U F

end

section

variable [Fintype 𝕜]

variable {E : Type}

/-- A minimal dependent set of coordinate forms. -/
structure Circuit (U : Space 𝕜 E) (C : Set E) : Prop where
  dep : rk U C < C.ncard
  minimal : ∀ S, S ⊂ C → rk U S = S.ncard

def CircuitDual (𝕜 : Type) [Field 𝕜] [Fintype 𝕜] : Prop :=
  ∀ {E : Type} [Fintype E] (U : Space 𝕜 E) (C : Set E),
    Circuit U C ↔ Cocut (Binary.dual U) Set.univ C

def SelectCircuit (𝕜 : Type) [Field 𝕜] [Fintype 𝕜] : Prop :=
  ∀ n k : ℕ, 4 ≤ n → 2 ≤ k → ∃ r : ℕ,
    ∀ {E : Type} [Fintype E] (U : Space 𝕜 E) (e : E),
      OmitBoth n U → r ≤ nullity U Set.univ →
      ∃ C : Set E, Circuit U C ∧ e ∉ C ∧ nullity U (insert e C) ≤ 2 ∧
        k * overlap U (insert e C) (insert e C)ᶜ ≤ nullity U Set.univ

def SparseSuffix (𝕜 : Type) [Field 𝕜] [Fintype 𝕜] : Prop :=
  ∀ n a : ℕ, 4 ≤ n → ∃ k : ℕ, 2 ≤ k ∧
    ∀ {E : Type} [Fintype E] (U : Space 𝕜 E) (A : Set E), OmitBoth n U →
      4 * (a+1) ≤ nullity U Set.univ → nullity U A ≤ 2 →
      k * overlap U A Aᶜ ≤ nullity U Set.univ →
      ∃ B : Set E, Disjoint A B ∧ a ≤ nullity U B ∧ overlap U A B ≤ 1

/-- Replacing a part by a single marked label, seen from the other part. -/
structure Compresses (U V : Space 𝕜 E) (A B : Set E) (f : E) : Prop where
  mark : f ∈ A
  keep : ∀ X ⊆ B, rk V X = rk U X
  read : ∀ X ⊆ B, ∀ Y ⊆ B, overlap V X (insert f Y) = overlap U X (A ∪ Y)
  off : ∀ C, Circuit V C → f ∉ C → C ⊆ B

def CompressMark (𝕜 : Type) [Field 𝕜] [Fintype 𝕜] : Prop :=
  ∀ {E : Type} [Fintype E] (n : ℕ) (U : Space 𝕜 E) (A B : Set E),
    OmitBoth n U → A.Nonempty → Disjoint A B → overlap U A B ≤ 1 →
    ∃ V : Space 𝕜 E, ∃ f : E, OmitBoth n V ∧ Compresses U V A B f ∧
      nullity U B ≤ nullity V Set.univ

end

section

variable [Fintype 𝕜]

variable {E : Type}

def band (C : ℕ → Set E) (a b : ℕ) : Set E := {x | ∃ i, a ≤ i ∧ i < b ∧ x ∈ C i}

structure Ordered (U : Space 𝕜 E) (C : ℕ → Set E) (e : E) (d : ℕ) : Prop where
  circuit : ∀ i < d, Circuit U (C i)
  apart : ∀ i < d, ∀ j < d, i ≠ j → Disjoint (C i) (C j)
  avoid : ∀ i < d, e ∉ C i
  split : ∀ j ≤ d, overlap U (band C 0 j) (insert e (band C j d)) ≤ 1

def AppendMarked (𝕜 : Type) [Field 𝕜] [Fintype 𝕜] : Prop :=
  ∀ {E : Type} [Fintype E] (U V : Space 𝕜 E) (C : ℕ → Set E) (D B : Set E)
    (e f : E) (d : ℕ), Ordered V C f d → Circuit U D → e ∉ D →
    Disjoint (insert e D) B → Compresses U V (insert e D) B f →
    ∃ L, Ordered U L e (d+1)

def OrderedCircuits (𝕜 : Type) [Field 𝕜] [Fintype 𝕜] : Prop :=
  ∀ n d : ℕ, 4 ≤ n → ∃ r : ℕ,
    ∀ {E : Type} [Fintype E] (U : Space 𝕜 E) (e : E),
      OmitBoth n U → r ≤ nullity U Set.univ → ∃ C : ℕ → Set E, Ordered U C e d

end

section

variable [Fintype 𝕜]

variable {E : Type}

structure Pieces (P : Set (Set E)) : Prop where
  nonempty : ∀ C ∈ P, C.Nonempty
  apart : ∀ C ∈ P, ∀ D ∈ P, C ≠ D → Disjoint C D

/-- Each block has trivial intersection with the span of all others. -/
def Skew (U : Space 𝕜 E) (P : Set (Set E)) : Prop :=
  ∀ C ∈ P, overlap U C (⋃₀ (P \ {C})) = 0

/-- The blocks are circuits in the quotient by A, with mutually independent spans. -/
structure Blocks (U : Space 𝕜 E) (A : Set E) (P : Set (Set E)) : Prop extends Pieces P where
  outside : Disjoint A (⋃₀ P)
  circuit : ∀ C ∈ P, Circuit (center U A) C
  skew : Skew (center U A) P
  price : overlap U A (⋃₀ P) ≤ 1

def ExtractBlocks (𝕜 : Type) [Field 𝕜] [Fintype 𝕜] : Prop :=
  ∀ {E : Type} [Fintype E] (U : Space 𝕜 E) (C : ℕ → Set E) (e : E) (m : ℕ),
    1 ≤ m → Ordered U C e (1 + (m-1)*m) →
    ∃ A : Set E, ∃ P : Set (Set E), P.ncard = m ∧ Blocks U A P

def LevelBlocks (𝕜 : Type) [Field 𝕜] [Fintype 𝕜] : Prop :=
  ∀ {E : Type} [Fintype E] (U : Space 𝕜 E) (A : Set E) (P : Set (Set E)) (d : ℕ),
    Blocks U A P → 2*d ≤ P.ncard + 1 →
    ∃ Q ⊆ P, Q.ncard = d ∧ Blocks U A Q ∧
      ∃ ε : ℕ, ε ≤ 1 ∧ ∀ C ∈ Q, overlap U A C = ε

end

section

variable [Fintype 𝕜]

variable {E : Type} [Fintype E]

/-- Dependencies on a set, extended by zero to the original labels. -/
def Dep (U : Space 𝕜 E) (S : Set E) : Prop :=
  ∃ x ∈ Binary.dual U, activeOn Set.univ x = S

/-- The support of a dependency is a union of strands. Each pair of strands supports a dependency. -/
structure Bundle (U : Space 𝕜 E) (P : Set (Set E)) : Prop extends Pieces P where
  whole : ∀ S ⊆ ⋃₀ P, Dep U S → ∀ C ∈ P, S ∩ C = ∅ ∨ C ⊆ S
  pair : ∀ C ∈ P, ∀ D ∈ P, C ≠ D → Dep U (C ∪ D)

def CircuitSupport (𝕜 : Type) [Field 𝕜] [Fintype 𝕜] : Prop :=
  ∀ {E : Type} [Fintype E] (U : Space 𝕜 E) (S : Set E),
    (Circuit U S → Dep U S) ∧
    (Dep U S → S.Nonempty → ∃ C ⊆ S, Circuit U C) ∧
    (∀ T, Disjoint S T → overlap U S T = 0 → Dep U (S ∪ T) → Dep U S ∧ Dep U T)

def BlockBundle (𝕜 : Type) [Field 𝕜] [Fintype 𝕜] : Prop :=
  ∀ {E : Type} [Fintype E] (U : Space 𝕜 E) (A : Set E) (P : Set (Set E)) (ε : ℕ),
    Blocks U A P → (∀ C ∈ P, overlap U A C = ε) → Bundle U P

def BundleExtraction (𝕜 : Type) [Field 𝕜] [Fintype 𝕜] : Prop :=
  ∀ n d : ℕ, 4 ≤ n → 1 ≤ d → ∃ r : ℕ, 1 ≤ r ∧
    ∀ {E : Type} [Fintype E] (U : Space 𝕜 E),
      OmitBoth n U → r ≤ nullity U Set.univ →
      ∃ P : Set (Set E), P.ncard = d ∧ Bundle U P

end

section

variable [Fintype 𝕜]

variable {E : Type}

/-- Empty strands are discarded after pinning. -/
def shorten (P : Set (Set E)) (J : Set E) := (fun C ↦ C \ J) '' {C ∈ P | ¬ C ⊆ J}

def straddling (P : Set (Set E)) (A : Set E) :=
  {C ∈ P | (C ∩ A).Nonempty ∧ (C \ A).Nonempty}

def PinBundle (𝕜 : Type) [Field 𝕜] [Fintype 𝕜] : Prop :=
  ∀ {E : Type} [Fintype E] (U : Space 𝕜 E) (P : Set (Set E)) (J : Set E),
    Bundle U P → J ⊆ ⋃₀ P →
    Bundle (center U J) (shorten P J) ∧ ⋃₀ (shorten P J) = (⋃₀ P) \ J ∧
      (shorten P J).ncard + {C ∈ P | C ⊆ J}.ncard = P.ncard

def DeleteBundle (𝕜 : Type) [Field 𝕜] [Fintype 𝕜] : Prop :=
  ∀ {E : Type} [Fintype E] (U : Space 𝕜 E) (P : Set (Set E)) (J : Set E),
    Bundle U P → Disjoint (⋃₀ P) J → (Bundle (free U J) P)

def CrossCount (𝕜 : Type) [Field 𝕜] [Fintype 𝕜] : Prop :=
  ∀ {E : Type} [Fintype E] (U : Space 𝕜 E) (P : Set (Set E)) (A : Set E),
    Bundle U P → (straddling P A).ncard ≤ cutOrder U A + 1

end

section

variable [Fintype 𝕜]

variable {E : Type}

/-- Independent circuit spans. -/
structure Direct (U : Space 𝕜 E) (P : Set (Set E)) : Prop extends Pieces P where
  circuit : ∀ C ∈ P, Circuit U C
  skew : Skew U P

def PairLinks (U : Space 𝕜 E) (P : Set (Set E)) (h : ℕ) : Prop :=
  ∀ C ∈ P, ∀ D ∈ P, C ≠ D →
    Connects (center U (⋃₀ (P \ {C,D}))) C D h

def CommonLinks (U : Space 𝕜 E) (P : Set (Set E)) (A : Set E) : Prop :=
  Disjoint (⋃₀ P) A ∧ ∀ C ∈ P, Connects U C A A.ncard

def SerialLinks (U : Space 𝕜 E) (P : Set (Set E)) (A : Set E) : Prop :=
  Disjoint (⋃₀ P) A ∧ ∃ f : Set E → ℕ, Set.InjOn f P ∧
    ∀ C ∈ P, Connects (center U (⋃₀ {D ∈ P | f D < f C})) C A A.ncard

def AllLinks (U : Space 𝕜 E) (P : Set (Set E)) (A : Set E) : Prop :=
  Disjoint (⋃₀ P) A ∧ ∀ C ∈ P, Connects (center U (⋃₀ (P \ {C}))) C A A.ncard

def OneReserve (𝕜 : Type) [Field 𝕜] [Fintype 𝕜] : Prop :=
  ∀ {E : Type} [Fintype E] (U : Space 𝕜 E) (P : Set (Set E)) (R : Set E),
    Bundle U P → R ∈ P → Direct (center U R) (P \ {R})

def PinDirect (𝕜 : Type) [Field 𝕜] [Fintype 𝕜] : Prop :=
  ∀ {E : Type} [Fintype E] (U : Space 𝕜 E) (P : Set (Set E)), Direct U P →
    Bundle U P ∧ ∀ Q ⊆ P, Direct (center U (⋃₀ Q)) (P \ Q)

def BeginSelection (𝕜 : Type) [Field 𝕜] [Fintype 𝕜] : Prop :=
  ∀ (g : ℕ → ℕ) (a d : ℕ), Monotone g → 1 ≤ a → 1 ≤ d →
    ∃ l h : ℕ, 1 ≤ l ∧ 1 ≤ h ∧
    ∀ {E : Type} [Fintype E] (U : Space 𝕜 E) (P : Set (Set E)),
      Controlled U g → Bundle U P → P.ncard = l → (∀ C ∈ P, h ≤ C.ncard) →
      ∃ Q ⊆ P, ∃ A : Set E, Q.ncard = d ∧ A.ncard = a ∧ CommonLinks U Q A

def WholeStrands (𝕜 : Type) [Field 𝕜] [Fintype 𝕜] : Prop :=
  ∀ n b : ℕ, 4 ≤ n → 1 ≤ b → ∃ t : ℕ, b ≤ t ∧
    ∀ d : ℕ, 3 ≤ d → ∃ r : ℕ, d ≤ r ∧
    ∀ {E : Type} [Fintype E] (U : Space 𝕜 E) (X Y : Set E) (P : Set (Set E)),
      OmitBoth n U → Disjoint X Y → Connects U X Y t →
      Bundle U P → Disjoint (X ∪ Y) (⋃₀ P) → r ≤ P.ncard →
      ∃ Q ⊆ P, Q.ncard = d ∧ Connects (center U (⋃₀ Q)) X Y b

def NoCircuitFamily (𝕜 : Type) [Field 𝕜] [Fintype 𝕜] : Prop :=
  ∀ n : ℕ, 4 ≤ n → ∃ m h : ℕ, 2 ≤ m ∧ 1 ≤ h ∧
    ∀ {E : Type} [Fintype E] (U : Space 𝕜 E) (P : Set (Set E)),
      OmitBoth n U → Direct U P → P.ncard = m → PairLinks U P h → False

end

section

variable [Fintype 𝕜]

variable {E : Type}

def LiftCircuit (𝕜 : Type) [Field 𝕜] [Fintype 𝕜] : Prop :=
  ∀ {E : Type} [Fintype E] (U : Space 𝕜 E) (D F : Set E),
    Circuit (center U D) F → Disjoint D F →
    ∃ C : Set E, Circuit U C ∧ F ⊆ C ∧ C ⊆ F ∪ D

def JoinCircuits (𝕜 : Type) [Field 𝕜] [Fintype 𝕜] : Prop :=
  ∀ {E : Type} [Fintype E] (U : Space 𝕜 E) (C F : Set E),
    Circuit U C → Circuit U F → Disjoint C F → overlap U C F = 0 →
    Connects U C F 1 →
    ∃ G : Set E, Circuit U G ∧ (G ∩ C).Nonempty ∧ C.ncard + F.ncard < 2 * G.ncard

def ConnectedPart (U : Space 𝕜 E) (A : Set E) : Prop :=
  cutOrder U A = 0 ∧ ∀ S ⊂ A, S.Nonempty → 0 < cutOrder U S

def Shorter (𝕜 : Type) [Field 𝕜] [Fintype 𝕜] : Prop :=
  ∀ {E : Type} [Fintype E] (U : Space 𝕜 E) (C A : Set E),
    ConnectedPart U A → C ⊆ A → Circuit U C → 2 ≤ C.ncard →
    (∀ D ⊆ A, Circuit U D → D.ncard ≤ C.ncard) →
    ∀ F ⊆ A, Circuit (center U C) F → F.ncard < C.ncard

def Balanced (U : Space 𝕜 E) (W : Set E) (p k : ℕ) : Prop :=
  ∀ S : Set E, p ≤ (W ∩ S).ncard → p ≤ (W \ S).ncard → k ≤ cutOrder U S

def LongCircuit (𝕜 : Type) [Field 𝕜] [Fintype 𝕜] : Prop :=
  ∀ {E : Type} [Fintype E] (U : Space 𝕜 E) (W : Set E) (p a : ℕ),
    1 ≤ p → 3*p ≤ W.ncard → Balanced U W p (a^2 + 1) →
    ∃ C : Set E, Circuit U C ∧ a < C.ncard

end

section

variable [Fintype 𝕜]

def CoStart (𝕜 : Type) [Field 𝕜] [Fintype 𝕜] : Prop :=
  ∀ {E : Type} [Fintype E] (U : Space 𝕜 E) (F C D : Set E) (k : ℕ),
    Flat U F → Simplifies U D → Lightest U F C D → Heavy U F k →
    let H := F \ C
    (rk U C ≤ (D ∩ C).ncard ∧
      ∃ J ⊆ H, Layer (center U J) H F ∧ rk (center U J) F = rk U C)

def CoPrune (𝕜 : Type) [Field 𝕜] [Fintype 𝕜] : Prop :=
  ∀ {E : Type} [Fintype E] (U : Space 𝕜 E) (F H J D : Set E) (k m w : ℕ),
    2 ≤ k → J ⊆ H → Layer (center U J) H F →
    (∀ B, Cocut U H B → w < Fintype.card 𝕜*k * (D ∩ B).ncard) →
    Fintype.card 𝕜*k * (D ∩ (H \ J)).ncard ≤ m * w →
    ∃ A ⊆ H, Layer (center U A) H F ∧ Heavy (center U A) H k ∧
      rk (center U J) H ≤ 2 ^ m * rk (center U A) H

def Tall (𝕜 : Type) [Field 𝕜] [Fintype 𝕜] : Prop :=
  ∀ n k a t : ℕ, 4 ≤ n → 2 ≤ k →
    (∀ {E : Type} [Fintype E] (U : Space 𝕜 E), OmitBoth n U →
      ∀ H, pts U H ≤ a * rk U H) →
    ∃ r : ℕ, ∀ {E : Type} [Fintype E] (U : Space 𝕜 E) (F : Set E),
      OmitBoth n U → Flat U F → Heavy U F k → r ≤ rk U F →
      ∃ J ⊆ F, ∃ G : ℕ → Set E, Ladder (center U J) G t ∧
        (n+1)^2 ≤ rk (center U J) (G 0) ∧ G t = F

end

section

namespace PanelDuality

variable {ι κ : Type} [Fintype ι] [Fintype κ] {V : Submodule 𝕜 (ι → 𝕜)}
    {H : Set ι} {f : κ → ι}

theorem dual_center {x : ι → 𝕜} :
    x ∈ Binary.dual (center V H) ↔ ∃ z ∈ Binary.dual V, ∀ i ∉ H, z i = x i := by
  rw [center,dual_inf]
  constructor
  · intro hx
    obtain ⟨z,hz,w,hw,rfl⟩ := Submodule.mem_sup.mp hx
    refine ⟨z,hz,fun i hi ↦ ?_⟩
    have mem : (Pi.single i 1 : ι → 𝕜) ∈ LinearMap.ker (restrictCoords 𝕜 H) := by
      apply LinearMap.mem_ker.mpr
      funext j
      have ne : j.val ≠ i := fun h ↦ hi (h ▸ j.property)
      simp [ne]
    have zero := mem_dual.mp hw _ mem
    rw [single_dotProduct,one_mul] at zero
    simp [zero]
  rintro ⟨z,hz,eq⟩
  refine Submodule.mem_sup.mpr ⟨z,hz,x-z,mem_dual.mpr ?_,add_sub_cancel ..⟩
  intro y hy
  apply Finset.sum_eq_zero
  intro i _
  by_cases hi : i ∈ H
  · have zero : y i = 0 := congrFun (LinearMap.mem_ker.mp hy) ⟨i,hi⟩
    rw [zero,zero_mul]
  simp [eq i hi]

end PanelDuality
end

section

variable [Fintype 𝕜]

variable {E : Type} {C : ℕ → Set E} {i j a b c d : ℕ}

theorem band_subset (ha : a ≤ c) (hb : d ≤ b) : band C c d ⊆ band C a b := by
  rintro x ⟨k,hk,hk',hx⟩
  exact ⟨k,ha.trans hk,hk'.trans_le hb,hx⟩

theorem in_band (ha : a ≤ i) (hb : i < b) : C i ⊆ band C a b :=
  fun _ hx ↦ ⟨i,ha,hb,hx⟩

theorem band_nil (C : ℕ → Set E) (h : b ≤ a) : band C a b = ∅ := by
  ext x
  simp only [band,Set.mem_ofPred_eq,Set.notMem_empty,iff_false]
  rintro ⟨k,_,_,_⟩
  omega

variable {U : Space 𝕜 E} {S T X Y : Set E}

omit [Fintype 𝕜] in
theorem overlap_comm (U : Space 𝕜 E) (S T : Set E) : overlap U S T = overlap U T S := by
  rw [overlap,overlap,add_comm,Set.union_comm]

variable [Fintype E]

omit [Fintype 𝕜] in
theorem overlap_right (U : Space 𝕜 E) (S T : Set E) : overlap U S T ≤ rk U T := by
  have := Linking.mono U (show S ⊆ S ∪ T from Set.subset_union_left)
  unfold overlap
  omega

omit [Fintype 𝕜] in
theorem overlap_mono (U : Space 𝕜 E) (s : S ⊆ X) (t : T ⊆ Y) :
    overlap U S T ≤ overlap U X Y := by
  apply (Capacity.mono_left U _ s).trans
  rw [overlap_comm,overlap_comm U X Y]
  exact Capacity.mono_left U _ t

omit [Fintype 𝕜] in
theorem overlap_pin (U : Space 𝕜 E) (X Y S : Set E) :
    overlap (center U S) X Y + overlap U S Y = overlap U (S ∪ X) Y := by
  have p := Outside.pin_rank U S X
  have q := Outside.pin_rank U S Y
  have r := Outside.pin_rank U S (X ∪ Y)
  rw [Set.union_comm] at p q
  rw [Set.union_comm _ S,← Set.union_assoc] at r
  have := Capacity.subadd (center U S) X Y
  have := Capacity.subadd U S Y
  have := Capacity.subadd U (S ∪ X) Y
  unfold overlap
  omega

omit [Fintype 𝕜] in
theorem overlap_zero_iff (U : Space 𝕜 E) (S T : Set E) :
    overlap U S T = 0 ↔ rk U (S ∪ T) = rk U S + rk U T := by
  have := Capacity.subadd U S T
  unfold overlap
  omega

omit [Fintype 𝕜] in
theorem nullity_mono (U : Space 𝕜 E) : Monotone (nullity U) := by
  intro S T h
  have size := Set.ncard_inter_add_ncard_sdiff_eq_ncard T S
  rw [Set.inter_eq_right.mpr h] at size
  have gain := Capacity.subadd U S (T \ S)
  rw [Set.union_sdiff_cancel h] at gain
  have := Capacity.card U (T \ S)
  unfold nullity
  omega

end

section

variable {E : Type} [Fintype E] {U : Space 𝕜 E} {C : Set E}

theorem nullity_add_dual_rank (U : Space 𝕜 E) (S : Set E) :
    nullity U S + rk (Binary.dual U) Sᶜ = rk (Binary.dual U) Set.univ := by
  have d := Padded.dual_rank (Binary.dual U) S
  rw [dual_dual,← rank_univ] at d
  have := Capacity.card U S
  unfold nullity
  omega

theorem nullity_univ (U : Space 𝕜 E) :
    nullity U Set.univ = rk (Binary.dual U) Set.univ := by
  simpa only [Set.compl_univ,rank_empty,add_zero] using nullity_add_dual_rank U Set.univ

theorem overlap_add_nullity (U : Space 𝕜 E) (A : Set E) :
    overlap U A Aᶜ + nullity U A = rk (Binary.dual U) A := by
  have le := Capacity.subadd U A Aᶜ
  have d := Padded.dual_rank U A
  rw [← rank_univ] at d
  have := Capacity.card U A
  unfold overlap nullity
  rw [Set.union_compl_self] at le ⊢
  omega

omit [Fintype E] in
theorem Circuit.nonempty (h : Circuit U C) : C.Nonempty := by
  rcases C.eq_empty_or_nonempty with rfl | ne
  · have := h.dep
    rw [Set.ncard_empty] at this
    omega
  exact ne

theorem Circuit.card_eq (h : Circuit U C) : C.ncard = rk U C + 1 := by
  obtain ⟨i,hi⟩ := h.nonempty
  have strict : C \ {i} ⊂ C := ⟨Set.sdiff_subset,fun le ↦ (le hi).2 rfl⟩
  have bound := Linking.mono U strict.1
  rw [h.minimal _ strict,Set.ncard_sdiff_singleton_of_mem hi] at bound
  have := h.dep
  omega

theorem Circuit.nullity_eq (h : Circuit U C) : nullity U C = 1 := by
  unfold nullity
  rw [h.card_eq]
  omega

theorem Circuit.nullity_insert (h : Circuit U C) (e : E) :
    1 ≤ nullity U (insert e C) ∧ nullity U (insert e C) ≤ 2 := by
  by_cases hit : e ∈ C
  · rw [Set.insert_eq_of_mem hit,h.nullity_eq]
    omega
  have lo := Linking.mono U (Set.subset_insert e C)
  have hi := Capacity.subadd U {e} C
  have one := Capacity.card U {e}
  rw [Set.singleton_union] at hi
  rw [Set.ncard_singleton] at one
  unfold nullity
  rw [Set.ncard_insert_of_notMem hit,h.card_eq]
  omega

theorem Circuit.cocut (h : Circuit U C) : Cocut (Binary.dual U) Set.univ C := by
  have dim := nullity_add_dual_rank U C
  rw [h.nullity_eq,add_comm] at dim
  refine ⟨Set.subset_univ _,?_,by rwa [Set.sdiff_eq,Set.univ_inter]⟩
  rw [Set.sdiff_eq,Set.univ_inter]
  apply Set.Subset.antisymm _ (sub_hull _ _)
  intro i hi
  change rk (Binary.dual U) (insert i Cᶜ) = rk (Binary.dual U) Cᶜ at hi
  intro hit
  have strict : C \ {i} ⊂ C := ⟨Set.sdiff_subset,fun le ↦ (le hit).2 rfl⟩
  have eq : (C \ {i})ᶜ = insert i Cᶜ := by ext; simp; tauto
  have full := nullity_add_dual_rank U (C \ {i})
  rw [nullity,h.minimal _ strict,eq,hi] at full
  omega

variable [Fintype 𝕜]

theorem circuitDual : CircuitDual 𝕜 := by
  intro E _ U C
  refine ⟨Circuit.cocut,fun co ↦ ?_⟩
  have dim := co.rank
  have flat := co.flat
  rw [Set.sdiff_eq,Set.univ_inter] at dim flat
  constructor
  · have eq := nullity_add_dual_rank U C
    unfold nullity at eq
    omega
  intro S strict
  obtain ⟨i,hi,out⟩ := Set.not_subset.mp strict.2
  have sub : Cᶜ ⊆ Sᶜ := Set.compl_subset_compl.mpr strict.1
  have lt : rk (Binary.dual U) Cᶜ < rk (Binary.dual U) Sᶜ := by
    refine lt_of_le_of_ne (Linking.mono _ sub) ?_
    intro eq
    have ins := Set.insert_subset (show i ∈ Sᶜ from out) sub
    have mem : i ∈ hull (Binary.dual U) Cᶜ := le_antisymm
      ((Linking.mono _ ins).trans_eq eq.symm) (Linking.mono _ (Set.subset_insert _ _))
    exact ((show hull (Binary.dual U) Cᶜ = Cᶜ from flat).subset mem) hi
  have eq := nullity_add_dual_rank U S
  have := Capacity.card U S
  unfold nullity at eq
  omega

end

section

variable {E : Type} [Fintype E] {U : Space 𝕜 E} {F G C : Set E}

omit [Fintype E] in
theorem Cocut.nonempty (h : Cocut U F C) : C.Nonempty := by
  rcases C.eq_empty_or_nonempty with rfl | ne
  · have rank := h.rank
    rw [Set.sdiff_empty] at rank
    omega
  exact ne

/-- Enlarge a nonspanning set to a hyperplane of the restriction. -/
theorem Flat.cocut_avoiding (flat : Flat U F) (sub : G ⊆ F) (lt : rk U G < rk U F) :
    ∃ C ⊆ F \ G, Cocut U F C := by
  let family := {A : Set E | G ⊆ A ∧ A ⊆ F ∧ rk U A < rk U F}
  obtain ⟨A,⟨ga,af,low⟩,best⟩ := Set.exists_max_image family Set.ncard family.toFinite
    ⟨G,Set.Subset.rfl,sub,lt⟩
  have closed : Flat U A := by
    have top : rk U (hull U A) < rk U F := by rwa [rank_hull]
    exact (Set.eq_of_subset_of_ncard_le (sub_hull U A)
      (best _ ⟨ga.trans (sub_hull U A),flat.contains_hull af,top⟩)).symm
  obtain ⟨e,he,off⟩ := Set.not_subset.mp (show ¬ F ⊆ A from
    fun le ↦ low.not_ge (Linking.mono U le))
  have full : rk U F ≤ rk U (insert e A) := by
    by_contra! bad
    have le := best _ ⟨ga.trans (Set.subset_insert e A),Set.insert_subset he af,bad⟩
    rw [Set.ncard_insert_of_notMem off] at le
    omega
  have hi := Capacity.subadd U A {e}
  have one := Capacity.card U {e}
  rw [Set.ncard_singleton] at one
  rw [Set.union_comm,Set.singleton_union] at hi
  have diff : F \ (F \ A) = A := by
    ext i
    have : i ∈ A → i ∈ F := fun h ↦ af h
    simp only [Set.mem_sdiff]
    tauto
  refine ⟨F \ A,fun i hi ↦ ⟨hi.1,fun gi ↦ hi.2 (ga gi)⟩,Set.sdiff_subset,?_,?_⟩
  · rwa [diff]
  · rw [diff]
    omega

/-- A word separating one point from the hyperplane separates its entire complement. -/
theorem Cocut.word (co : Cocut U F C) (flat : Flat U F) :
    ∃ x ∈ U, activeOn F x = C := by
  obtain ⟨e,he⟩ := co.nonempty
  have out (i : E) (hi : i ∈ C) : i ∉ hull U (F \ C) :=
    fun h ↦ ((show hull U (F \ C) = F \ C from co.flat).subset h).2 hi
  have ne := out e he
  rw [mem_hull] at ne
  push Not at ne
  obtain ⟨x,hx,nz⟩ := ne
  have zero (i : E) (hi : i ∈ F \ C) : x i = 0 :=
    congrFun (LinearMap.mem_ker.mp hx.2) ⟨i,hi⟩
  refine ⟨x,hx.1,Set.Subset.antisymm ?_ ?_⟩
  · rintro i ⟨hi,live⟩
    by_contra miss
    exact live (zero i ⟨hi,miss⟩)
  intro i hi
  refine ⟨co.sub hi,fun z ↦ nz ?_⟩
  have sub : insert i (F \ C) ⊆ F := Set.insert_subset (co.sub hi) Set.sdiff_subset
  have rank : rk U (insert i (F \ C)) = rk U F := by
    have rise : rk U (insert i (F \ C)) ≠ rk U (F \ C) := out i hi
    have lo := Linking.mono U (Set.subset_insert i (F \ C))
    have up := Linking.mono U sub
    have eq := co.rank
    omega
  have member := (flat.hull_eq_of_rank sub rank).symm.subset (co.sub he)
  apply (mem_hull U _ _).mp member x
  refine ⟨hx.1,LinearMap.mem_ker.mpr ?_⟩
  funext j
  change x j.val = 0
  rcases j.property with eq | hj
  · rwa [eq]
  exact zero _ hj

variable [Fintype 𝕜]

theorem coSupport : CoSupport 𝕜 := by
  intro E _ U F flat
  refine ⟨?_,fun _ co ↦ co.word flat,?_⟩
  · intro pos
    obtain ⟨C,_,co⟩ := flat.cocut_avoiding (Set.empty_subset F) (by rwa [rank_empty])
    exact ⟨C,co⟩
  rintro x hx ⟨i,hi,live⟩
  let G := F \ activeOn F x
  have pin : x ∈ center U G := by
    refine ⟨hx,LinearMap.mem_ker.mpr ?_⟩
    funext j
    change x j.val = 0
    by_contra nz
    exact j.property.2 ⟨j.property.1,nz⟩
  have sub : G ⊆ F := Set.sdiff_subset
  have lt : rk U G < rk U F := by
    refine lt_of_le_of_ne (Linking.mono U sub) ?_
    intro eq
    exact live ((mem_hull U G i).mp ((flat.hull_eq_of_rank sub eq).symm.subset hi) x pin)
  obtain ⟨C,avoids,co⟩ := flat.cocut_avoiding sub lt
  refine ⟨C,?_,co⟩
  intro j hj
  by_contra miss
  exact (avoids hj).2 ⟨(avoids hj).1,miss⟩

end

section

variable {E : Type} [Fintype E] {U : Space 𝕜 E} {S T : Set E}

theorem Dep.word (s : Dep U S) : ∃ x ∈ Binary.dual U, ∀ i, x i ≠ 0 ↔ i ∈ S := by
  obtain ⟨x,hx,rfl⟩ := s
  exact ⟨x,hx,fun i ↦ ⟨fun nz ↦ ⟨Set.mem_univ _,nz⟩,fun h ↦ h.2⟩⟩

theorem Dep.empty (U : Space 𝕜 E) : Dep U ∅ :=
  ⟨0,(Binary.dual U).zero_mem,by ext; simp [activeOn]⟩

theorem Dep.add (s : Dep U S) (t : Dep U T) (dis : Disjoint S T) : Dep U (S ∪ T) := by
  obtain ⟨x,hx,ex⟩ := s.word
  obtain ⟨y,hy,ey⟩ := t.word
  refine ⟨x+y,(Binary.dual U).add_mem hx hy,?_⟩
  ext i
  simp only [activeOn,Set.mem_ofPred_eq,Set.mem_univ,true_and,Pi.add_apply,Set.mem_union]
  by_cases hi : i ∈ S
  · have zero : y i = 0 := not_ne_iff.mp (mt (ey i).mp (Set.disjoint_left.mp dis hi))
    simp [zero,hi,ex]
  have zero : x i = 0 := not_ne_iff.mp (mt (ex i).mp hi)
  simp [zero,hi,ey]

theorem Dep.pin (s : Dep U S) (T : Set E) : Dep (center U T) (S \ T) := by
  obtain ⟨x,hx,ex⟩ := s.word
  refine ⟨Tᶜ.indicator x,PanelDuality.dual_center.mpr ⟨x,hx,fun i hi ↦
    (Set.indicator_of_mem (Set.mem_compl hi) x).symm⟩,?_⟩
  ext i
  by_cases hit : i ∈ T <;> simp [activeOn,hit,ex]

theorem Dep.unpin (s : Dep (center U T) S) (dis : Disjoint S T) :
    ∃ D ⊆ T, Dep U (S ∪ D) := by
  obtain ⟨x,hx,ex⟩ := s.word
  obtain ⟨y,hy,same⟩ := PanelDuality.dual_center.mp hx
  refine ⟨T ∩ activeOn Set.univ y,Set.inter_subset_left,y,hy,?_⟩
  ext i
  by_cases hit : i ∈ T
  · have miss : i ∉ S := fun hi ↦ Set.disjoint_left.mp dis hi hit
    simp [miss,hit]
  simp [activeOn,hit,same i hit,ex]

end

section

variable {E : Type} [Fintype E] {U : Space 𝕜 E} {S T : Set E}

theorem Circuit.dependency (h : Circuit U S) : Dep U S :=
  h.cocut.word (Set.Subset.antisymm (Set.subset_univ _) (sub_hull _ _))

variable [Fintype 𝕜]

theorem Dep.exists_circuit (s : Dep U S) (ne : S.Nonempty) : ∃ C ⊆ S, Circuit U C := by
  obtain ⟨x,hx,rfl⟩ := s
  have flat : Flat (Binary.dual U) Set.univ :=
    Set.Subset.antisymm (Set.subset_univ _) (sub_hull _ _)
  obtain ⟨C,sub,co⟩ := (coSupport _ _ flat).2.2 x hx ne
  exact ⟨C,sub,(circuitDual U C).mpr co⟩

omit [Fintype 𝕜] in
/-- Zero overlap ensures that all readings on the first side survive pinning
the second side. -/
theorem project_center_of_overlap (zero : overlap U S T = 0) :
    project (center U T) S = project U S := by
  refine Submodule.eq_of_le_of_finrank_eq (project_mono inf_le_left _) ?_
  change rk (center U T) S = rk U S
  have := Outside.pin_rank U T S
  have := (overlap_zero_iff U S T).mp zero
  omega

omit [Fintype 𝕜] in
theorem Dep.of_pin (s : Dep (center U T) S) (zero : overlap U S T = 0) : Dep U S := by
  obtain ⟨x,hx,eq⟩ := s
  refine ⟨x,mem_dual.mpr ?_,eq⟩
  intro y hy
  have mem : restrictCoords 𝕜 S y ∈ project (center U T) S :=
    (project_center_of_overlap zero).ge (mem_project.mpr ⟨y,hy,rfl⟩)
  obtain ⟨z,hz,same⟩ := mem_project.mp mem
  refine Eq.trans ?_ (mem_dual.mp hx z hz)
  apply Finset.sum_congr rfl
  intro i _
  by_cases hit : i ∈ S
  · have sameAt : z i = y i := congrFun same ⟨i,hit⟩
    rw [sameAt]
  have off : x i = 0 := by
    by_contra nz
    exact hit (eq.subset ⟨Set.mem_univ _,nz⟩)
  rw [off,mul_zero,mul_zero]

omit [Fintype 𝕜] in
theorem Dep.split (s : Dep U (S ∪ T)) (dis : Disjoint S T) (zero : overlap U S T = 0) :
    Dep U S ∧ Dep U T := by
  have left : Dep U S := by
    apply Dep.of_pin _ zero
    have eq : (S ∪ T) \ T = S := by
      ext i
      have : i ∈ S → i ∉ T := fun hi ↦ Set.disjoint_left.mp dis hi
      simp only [Set.mem_sdiff,Set.mem_union]
      tauto
    rw [← eq]
    exact s.pin T
  refine ⟨left,?_⟩
  have eq : (S ∪ T) \ S = T := by
    ext i
    have : i ∈ S → i ∉ T := fun hi ↦ Set.disjoint_left.mp dis hi
    simp only [Set.mem_sdiff,Set.mem_union]
    tauto
  rw [← eq]
  apply Dep.of_pin (s.pin S)
  rwa [eq,overlap_comm]

theorem circuitSupport : CircuitSupport 𝕜 := by
  intro E _ U S
  exact ⟨Circuit.dependency,Dep.exists_circuit,fun _ dis zero s ↦ s.split dis zero⟩

end

section

variable [Fintype 𝕜]

variable {E : Type} {U : Space 𝕜 E} {A B S C D : Set E} {P Q : Set (Set E)}

theorem Pieces.subset (p : Pieces P) (sub : Q ⊆ P) : Pieces Q :=
  ⟨fun C c ↦ p.nonempty C (sub c),fun C c D d ↦ p.apart C (sub c) D (sub d)⟩

theorem Pieces.rest (p : Pieces P) (c : C ∈ P) : Disjoint C (⋃₀ (P \ {C})) := by
  refine Set.disjoint_left.mpr ?_
  rintro x xc ⟨D,⟨d,ne⟩,xd⟩
  exact Set.disjoint_left.mp (p.apart D d C c ne) xd xc

variable [Fintype E]

omit [Fintype 𝕜] in
theorem Bundle.subset (h : Bundle U P) (sub : Q ⊆ P) : Bundle U Q :=
  ⟨h.toPieces.subset sub,fun _ a d _ c ↦ h.whole _ (a.trans (Set.sUnion_mono sub)) d _ (sub c),
    fun _ c _ d ↦ h.pair _ (sub c) _ (sub d)⟩

omit [Fintype 𝕜] in
theorem Blocks.one (h : Blocks U A P) (c : C ∈ P) : overlap U A C ≤ 1 :=
  (overlap_mono U Set.Subset.rfl (Set.subset_sUnion_of_mem c)).trans h.price

omit [Fintype 𝕜] in
theorem Blocks.zero (h : Blocks U A P) (c : C ∈ P) (z : overlap U A C = 0) :
    Circuit U C := by
  have rank (S : Set E) (s : S ⊆ C) : rk (center U A) S = rk U S := by
    have l := Nat.eq_zero_of_le_zero ((overlap_mono U Set.Subset.rfl s).trans_eq z)
    have r := Outside.pin_rank U A S
    rw [Set.union_comm,(overlap_zero_iff _ _ _).mp l] at r
    omega
  have circ := h.circuit C c
  refine ⟨by rw [← rank C Set.Subset.rfl]; exact circ.dep,fun S s ↦ ?_⟩
  rw [← rank S s.1]
  exact circ.minimal S s

end

section

namespace Blocks

variable {E : Type} [Fintype E] {U : Space 𝕜 E} {A C D : Set E} {P : Set (Set E)}

private theorem restore (U : Space 𝕜 E) (A S : Set E) :
    rk U S = rk (center U A) S + overlap U A S := by
  have pin := Outside.pin_rank U A S
  rw [Set.union_comm] at pin
  have := Capacity.subadd U A S
  unfold overlap
  omega

private theorem additive (h : Blocks U A P) (c : C ∈ P) (d : D ∈ P) (ne : C ≠ D)
    {X Y : Set E} (sx : X ⊆ C) (sy : Y ⊆ D) :
    rk (center U A) (X ∪ Y) = rk (center U A) X + rk (center U A) Y := by
  apply (overlap_zero_iff _ _ _).mp
  have sub : D ⊆ ⋃₀ (P \ {C}) := Set.subset_sUnion_of_mem ⟨d,ne.symm⟩
  exact Nat.eq_zero_of_le_zero ((overlap_mono _ sx (sy.trans sub)).trans_eq (h.skew C c))

/-- If the second block is incomplete, the union is independent. -/
private theorem partial_rank (h : Blocks U A P) (c : C ∈ P) (d : D ∈ P) (ne : C ≠ D)
    (hc : overlap U A C = 1) {S : Set E} (sub : S ⊆ C ∪ D) (miss : ¬ D ⊆ S) :
    rk U S = S.ncard := by
  have left : rk U (S ∩ C) = (S ∩ C).ncard := by
    rcases eq_or_ne (S ∩ C) C with eq | neq
    · rw [eq, restore U A C, hc, (h.circuit C c).card_eq]
    have strict : S ∩ C ⊂ C := Set.ssubset_iff_subset_ne.mpr ⟨Set.inter_subset_right,neq⟩
    have := (h.circuit C c).minimal _ strict
    have := restore U A (S ∩ C)
    have := Capacity.card U (S ∩ C)
    omega
  have right := (h.circuit D d).minimal (S ∩ D)
    ⟨Set.inter_subset_right,fun le ↦ miss (le.trans Set.inter_subset_left)⟩
  have dis : Disjoint (S ∩ C) (S ∩ D) :=
    (h.apart C c D d ne).mono Set.inter_subset_right Set.inter_subset_right
  have split : S ∩ C ∪ S ∩ D = S := by
    rw [← Set.inter_union_distrib_left,Set.inter_eq_self_of_subset_left sub]
  have sum := h.additive c d ne (X := S ∩ C) (Y := S ∩ D)
    Set.inter_subset_right Set.inter_subset_right
  have count := Set.ncard_union_eq dis
  rw [split] at sum count
  have := restore U A (S ∩ C)
  have := restore U A S
  have := overlap_mono U (Set.Subset.rfl (s := A)) (Set.inter_subset_left (s := S) (t := C))
  have := Capacity.card U S
  omega

variable [Fintype 𝕜]

omit [Fintype 𝕜] in
theorem pair_pos (h : Blocks U A P) (c : C ∈ P) (d : D ∈ P) (ne : C ≠ D)
    (hc : overlap U A C = 1) (hd : overlap U A D = 1) : Circuit U (C ∪ D) := by
  constructor
  · have sub : C ∪ D ⊆ ⋃₀ P :=
      Set.union_subset (Set.subset_sUnion_of_mem c) (Set.subset_sUnion_of_mem d)
    have cost := (overlap_mono U Set.Subset.rfl sub).trans h.price
    rw [restore U A, h.additive c d ne Set.Subset.rfl Set.Subset.rfl,
      Set.ncard_union_eq (h.apart C c D d ne), (h.circuit C c).card_eq, (h.circuit D d).card_eq]
    omega
  intro S ss
  by_cases full : D ⊆ S
  · exact h.partial_rank d c ne.symm hd (ss.1.trans (Set.union_comm _ _).subset)
      (fun le ↦ ss.2 (Set.union_subset le full))
  exact h.partial_rank c d ne hc ss.1 full

end Blocks
end

section

variable {E : Type} [Fintype E] {U : Space 𝕜 E} {A : Set E} {P Q : Set (Set E)}

theorem Blocks.subset (h : Blocks U A P) (sub : Q ⊆ P) : Blocks U A Q := by
  have incl := Set.sUnion_mono sub
  refine ⟨⟨fun C c ↦ h.nonempty C (sub c),
    fun C c D d ↦ h.apart C (sub c) D (sub d)⟩, h.outside.mono_right incl,
    fun C c ↦ h.circuit C (sub c), ?_, (overlap_mono _ Set.Subset.rfl incl).trans h.price⟩
  intro C c
  have le : ⋃₀ (Q \ {C}) ⊆ ⋃₀ (P \ {C}) :=
    Set.sUnion_mono (fun _ m ↦ ⟨sub m.1,m.2⟩)
  exact Nat.eq_zero_of_le_zero ((overlap_mono _ Set.Subset.rfl le).trans_eq (h.skew C (sub c)))

variable [Fintype 𝕜]

theorem levelBlocks : LevelBlocks 𝕜 := by
  intro E _ U A P d h many
  let Z := {C : Set E | overlap U A C = 0}
  have count := Set.ncard_inter_add_ncard_sdiff_eq_ncard P Z
  by_cases enough : d ≤ (P ∩ Z).ncard
  · obtain ⟨Q,sub,card⟩ := Set.exists_subset_card_eq enough
    have inside := sub.trans Set.inter_subset_left
    exact ⟨Q,inside,card,h.subset inside,0,by decide,fun _ m ↦ (sub m).2⟩
  obtain ⟨Q,sub,card⟩ := Set.exists_subset_card_eq (show d ≤ (P \ Z).ncard by omega)
  have inside := sub.trans Set.sdiff_subset
  refine ⟨Q,inside,card,h.subset inside,1,le_rfl,?_⟩
  intro C c
  have pos : overlap U A C ≠ 0 := (sub c).2
  have le := (overlap_mono U Set.Subset.rfl (Set.subset_sUnion_of_mem (inside c))).trans h.price
  omega

end

section

variable [Fintype 𝕜]

variable {E : Type} [Fintype E] {U : Space 𝕜 E} {A B S C D : Set E} {P : Set (Set E)}

theorem isolate (support : CircuitSupport 𝕜) (s : S ⊆ ⋃₀ P) (d : Dep U S) (sep : Skew U P)
    (c : C ∈ P) : Dep U (S ∩ C) := by
  have sub : S \ C ⊆ ⋃₀ (P \ {C}) := by
    rintro x ⟨xs,xc⟩
    obtain ⟨D,hd,xd⟩ := s xs
    exact ⟨D,⟨hd,fun eq ↦ xc ((show D = C from eq) ▸ xd)⟩,xd⟩
  have dis : Disjoint (S ∩ C) (S \ C) := Set.disjoint_left.mpr fun _ a b ↦ b.2 a.2
  have eq := Nat.eq_zero_of_le_zero
    ((overlap_mono U (Set.inter_subset_right (s := S)) sub).trans_eq (sep C c))
  exact ((support U (S ∩ C)).2.2 _ dis eq (by rwa [Set.inter_union_sdiff])).1

theorem circuit_part (support : CircuitSupport 𝕜) (circ : Circuit U C) (d : Dep U (S ∩ C)) :
    S ∩ C = ∅ ∨ C ⊆ S := by
  rcases (S ∩ C).eq_empty_or_nonempty with eq|ne
  · exact Or.inl eq
  obtain ⟨D,sub,h⟩ := (support U _).2.1 d ne
  right
  refine Set.Subset.trans ?_ (sub.trans Set.inter_subset_left)
  by_contra bad
  have rank := circ.minimal D ⟨sub.trans Set.inter_subset_right,bad⟩
  exact h.dep.ne rank

theorem blockBundle : BlockBundle 𝕜 := by
  intro E _ U A P ε h same
  refine ⟨h.toPieces,?_,?_⟩
  · intro S sub dep C c
    have d := dep.pin A
    have eq : S \ A = S := Set.Subset.antisymm Set.sdiff_subset
      fun _ s ↦ ⟨s,Set.disjoint_left.mp h.outside.symm (sub s)⟩
    rw [eq] at d
    exact circuit_part circuitSupport (h.circuit C c) (isolate circuitSupport sub d h.skew c)
  · intro C c D d ne
    have l := same C c
    have r := same D d
    by_cases z : ε = 0
    · exact (h.zero c (l.trans z)).dependency.add (h.zero d (r.trans z)).dependency (h.apart C c D d ne)
    have := h.one c
    exact (h.pair_pos c d ne (by omega) (by omega)).dependency

end

section

variable [Fintype 𝕜]

variable {E : Type} {P : Set (Set E)} {J S : Set E} {U : Space 𝕜 E}

theorem Pieces.shorten_inj (h : Pieces P) (J : Set E) :
    Set.InjOn (fun C ↦ C \ J) {C ∈ P | ¬ C ⊆ J} := by
  rintro C ⟨c,live⟩ D ⟨d,_⟩ same
  by_contra ne
  obtain ⟨x,xc,xj⟩ := Set.not_subset.mp live
  have xd : x ∈ D \ J := (show C \ J = D \ J from same).subset ⟨xc,xj⟩
  exact Set.disjoint_left.mp (h.apart C c D d ne) xc xd.1

theorem Pieces.shortened (h : Pieces P) (J : Set E) : Pieces (shorten P J) := by
  constructor
  · rintro _ ⟨C,⟨_,live⟩,rfl⟩
    obtain ⟨x,xc,xj⟩ := Set.not_subset.mp live
    exact ⟨x,xc,xj⟩
  rintro _ ⟨C,⟨c,_⟩,rfl⟩ _ ⟨D,⟨d,_⟩,rfl⟩ ne
  exact (h.apart C c D d (fun eq ↦ ne (congrArg (fun X ↦ X \ J) eq))).mono
    Set.sdiff_subset Set.sdiff_subset

theorem sUnion_shorten (P : Set (Set E)) (J : Set E) :
    ⋃₀ (shorten P J) = (⋃₀ P) \ J := by
  refine Set.Subset.antisymm ?_ ?_
  · rintro x ⟨_,⟨C,⟨c,_⟩,rfl⟩,xc,xj⟩
    exact ⟨⟨C,c,xc⟩,xj⟩
  rintro x ⟨⟨C,c,xc⟩,xj⟩
  exact ⟨C \ J,⟨C,⟨c,fun sub ↦ xj (sub xc)⟩,rfl⟩,xc,xj⟩

variable [Fintype E]

theorem Pieces.ncard_shorten (h : Pieces P) (J : Set E) :
    (shorten P J).ncard + {C ∈ P | C ⊆ J}.ncard = P.ncard := by
  rw [shorten,(h.shorten_inj J).ncard_image,add_comm]
  exact Set.ncard_inter_add_ncard_sdiff_eq_ncard P {C | C ⊆ J}

theorem pinBundle : PinBundle 𝕜 := by
  intro E _ U P J h sub
  refine ⟨⟨h.toPieces.shortened J,?_,?_⟩,sUnion_shorten P J,h.toPieces.ncard_shorten J⟩
  · rintro S inside dep _ ⟨C,⟨c,_⟩,rfl⟩
    rw [sUnion_shorten] at inside
    have dis := Set.disjoint_left.mpr (show ∀ ⦃x⦄, x ∈ S → x ∉ J from
      fun _ hx ↦ (inside hx).2)
    obtain ⟨D,ds,lift⟩ := dep.unpin dis
    have inc := Set.union_subset (inside.trans Set.sdiff_subset) (ds.trans sub)
    rcases h.whole _ inc lift C c with empty|full
    · left
      exact Set.eq_empty_of_subset_empty ((Set.inter_subset_inter
        Set.subset_union_left Set.sdiff_subset).trans empty.subset)
    right
    rintro x ⟨xc,xj⟩
    exact (full xc).resolve_right (fun xd ↦ xj (ds xd))
  rintro _ ⟨C,⟨c,_⟩,rfl⟩ _ ⟨D,⟨d,_⟩,rfl⟩ ne
  have diff : C ≠ D := fun eq ↦ ne (congrArg (fun X ↦ X \ J) eq)
  have eq : (C ∪ D) \ J = (C \ J) ∪ (D \ J) := by
    ext x
    simp only [Set.mem_sdiff,Set.mem_union]
    tauto
  rw [← eq]
  exact (h.pair C c D d diff).pin J

omit [Fintype 𝕜] in
theorem Dep.free_iff (dis : Disjoint S J) : Dep (free U J) S ↔ Dep U S := by
  rw [Dep,free,dual_dual]
  constructor
  · rintro ⟨x,hx,eq⟩
    exact ⟨x,hx.1,eq⟩
  rintro ⟨x,hx,eq⟩
  refine ⟨x,⟨hx,LinearMap.mem_ker.mpr ?_⟩,eq⟩
  funext i
  change x i = 0
  by_contra nz
  exact Set.disjoint_left.mp dis (eq.subset ⟨Set.mem_univ _,nz⟩) i.property

theorem deleteBundle : DeleteBundle 𝕜 := by
  intro E _ U P J h dis
  refine ⟨h.toPieces,fun S sub dep ↦ h.whole S sub ((Dep.free_iff
    (dis.mono_left sub)).mp dep),?_⟩
  intro C c D d ne
  exact (Dep.free_iff (dis.mono_left (Set.union_subset (Set.subset_sUnion_of_mem c)
    (Set.subset_sUnion_of_mem d)))).mpr (h.pair C c D d ne)

end

section

variable {E : Type} [Fintype E] {U : Space 𝕜 E} {P Q : Set (Set E)} {C : Set E}

theorem Direct.subset (dir : Direct U P) (sub : Q ⊆ P) : Direct U Q := by
  refine ⟨dir.toPieces.subset sub,fun C c ↦ dir.circuit C (sub c),?_⟩
  intro C c
  have incl : ⋃₀ (Q \ {C}) ⊆ ⋃₀ (P \ {C}) :=
    Set.sUnion_mono (fun _ m ↦ ⟨sub m.1,m.2⟩)
  exact Nat.eq_zero_of_le_zero ((overlap_mono U Set.Subset.rfl incl).trans_eq
    (dir.skew C (sub c)))

variable [Fintype 𝕜]

theorem Direct.bundle (dir : Direct U P) : Bundle U P := by
  refine ⟨dir.toPieces,?_,?_⟩
  · intro S sub dep C c
    exact circuit_part circuitSupport (dir.circuit C c) (isolate circuitSupport sub dep dir.skew c)
  intro C c D d ne
  exact (dir.circuit C c).dependency.add (dir.circuit D d).dependency (dir.apart C c D d ne)

namespace Reserve

omit [Fintype E] in
theorem avoid (p : Pieces P) (sub : Q ⊆ P) (c : C ∈ P \ Q) :
    C \ (⋃₀ Q) = C := by
  have inc : Q ⊆ P \ {C} := by
    intro D d
    exact ⟨sub d,fun eq ↦ c.2 ((show D = C from eq) ▸ d)⟩
  have dis := (p.rest c.1).mono_right (Set.sUnion_mono inc)
  exact Set.Subset.antisymm Set.sdiff_subset fun _ h ↦ ⟨h,Set.disjoint_left.mp dis h⟩

theorem pin (h : Bundle U P) (sub : Q ⊆ P) : Bundle (center U (⋃₀ Q)) (P \ Q) := by
  apply (pinBundle U P (⋃₀ Q) h (Set.sUnion_mono sub)).1.subset
  intro C c
  have eq := avoid h.toPieces sub c
  obtain ⟨i,hi⟩ := h.nonempty C c.1
  exact ⟨C,⟨c.1,fun le ↦ (eq.symm.subset hi).2 (le hi)⟩,eq⟩

theorem strand (h : Bundle U P) (c : C ∈ P) (dep : Dep U C) : Circuit U C := by
  obtain ⟨S,sub,circ⟩ := dep.exists_circuit (h.nonempty C c)
  have whole := h.whole S (sub.trans (Set.subset_sUnion_of_mem c)) circ.dependency C c
  have eq : S = C := Set.Subset.antisymm sub (whole.resolve_left fun empty ↦ by
    obtain ⟨i,hi⟩ := circ.nonempty
    exact empty.subset ⟨hi,sub hi⟩)
  exact eq ▸ circ

theorem direct (h : Bundle U P) (all : ∀ C ∈ P, Dep U C) : Direct U P := by
  refine ⟨h.toPieces,fun C c ↦ strand h c (all C c),?_⟩
  intro C c
  let Q := P \ {C}
  have out : C ∈ P \ Q := ⟨c,fun bad ↦ bad.2 rfl⟩
  have sub : Q ⊆ P := Set.sdiff_subset
  have dep := (all C c).pin (⋃₀ Q)
  rw [avoid h.toPieces sub out] at dep
  have old := (strand h c (all C c)).card_eq
  have new := (strand (pin h sub) out dep).card_eq
  apply (overlap_zero_iff U C (⋃₀ Q)).mpr
  rw [← Outside.pin_rank]
  omega

end Reserve
end

section

variable [Fintype 𝕜]

variable {E : Type} {U : Space 𝕜 E} {J B H D : Set E}

omit [Fintype 𝕜] in
theorem center_union (U : Space 𝕜 E) (J B : Set E) :
    center U (J ∪ B) = center (center U J) B := by
  ext x
  simp only [mem_center_iff,Set.forall_mem_union,and_assoc]

variable [Fintype E]

omit [Fintype 𝕜] in
/-- A complementary flat in the contraction contains all previously pinned
labels, so the cocircuit avoids those labels and lifts without modification. -/
theorem Cocut.unpin (h : Cocut (center U J) H B) (sub : J ⊆ H) :
    Cocut U H B ∧ B ⊆ H \ J := by
  have flat := h.flat
  rw [Flat,hull_center] at flat
  have avoid : J ⊆ H \ B := Set.subset_union_right.trans
    ((sub_hull U ((H \ B) ∪ J)).trans flat.subset)
  rw [Set.union_eq_self_of_subset_right avoid] at flat
  refine ⟨⟨h.sub,flat,?_⟩,fun i hi ↦ ⟨h.sub hi,fun hj ↦ (avoid hj).2 hi⟩⟩
  have := Height.pinned_rank U avoid
  have := Height.pinned_rank U sub
  have := h.rank
  omega

namespace Pruning

theorem consume {w k m : ℕ} (sub : J ⊆ H) (cut : Cocut (center U J) H B)
    (large : ∀ B, Cocut U H B → w < Fintype.card 𝕜*k * (D ∩ B).ncard)
    (budget : Fintype.card 𝕜*k * (D ∩ (H \ J)).ncard ≤ m * w) :
    Fintype.card 𝕜*k * (D ∩ (H \ (J ∪ B))).ncard + w < m * w := by
  obtain ⟨original,rest⟩ := cut.unpin sub
  have count := Set.ncard_inter_add_ncard_sdiff_eq_ncard (D ∩ (H \ J)) B
  have hit : D ∩ (H \ J) ∩ B = D ∩ B := by
    rw [Set.inter_assoc,Set.inter_eq_right.mpr rest]
  have left : (D ∩ (H \ J)) \ B = D ∩ (H \ (J ∪ B)) := by
    ext i
    simp only [Set.mem_sdiff,Set.mem_inter_iff,Set.mem_union]
    tauto
  rw [hit,left] at count
  rw [← count,Nat.mul_add] at budget
  have := large B original
  omega

omit [Fintype 𝕜] in
theorem half {k : ℕ} (hk : 2 ≤ k) (cut : Cocut (center U J) H B)
    (low : k * rk (center U J) B ≤ rk (center U J) H) :
    rk (center U J) H ≤ 2 * rk (center U (J ∪ B)) H := by
  rw [center_union]
  have := Height.pinned_rank (center U J) cut.sub
  have := (Nat.mul_le_mul_right _ hk).trans low
  omega

end Pruning

theorem coPrune : CoPrune 𝕜 := by
  intro E _ U F H J D k m w hk sub layer large budget
  induction m generalizing J with
  | zero =>
    refine ⟨J,sub,layer,?_,by simp⟩
    intro B cut
    have := Pruning.consume sub cut large budget
    rw [zero_mul] at this
    exact (Nat.not_lt_zero _ this).elim
  | succ m ih =>
    by_cases heavy : Heavy (center U J) H k
    · refine ⟨J,sub,layer,heavy,?_⟩
      exact Nat.le_mul_of_pos_left _ (by positivity)
    unfold Heavy at heavy
    push Not at heavy
    obtain ⟨B,cut,low⟩ := heavy
    have next := Pruning.consume sub cut large budget
    rw [Nat.succ_mul m w] at next
    have step := Height.pinned_layer layer cut.sub
    rw [← center_union] at step
    obtain ⟨A,inside,top,heavy,rank⟩ :=
      ih (J ∪ B) (Set.union_subset sub cut.sub) step (by omega)
    refine ⟨A,inside,top,heavy,(Pruning.half hk cut low).trans ?_⟩
    rw [pow_succ',mul_assoc]
    exact Nat.mul_le_mul_left _ rank

end

section

variable [Fintype 𝕜]

variable {E : Type} [Fintype E] {U : Space 𝕜 E} {F C D : Set E}

theorem Lightest.le_word (light : Lightest U F C D) (flat : Flat U F)
    {x : E → 𝕜} (hx : x ∈ U) (live : (activeOn F x).Nonempty) :
    (D ∩ C).ncard ≤ (D ∩ activeOn F x).ncard := by
  obtain ⟨A,sub,co⟩ := (coSupport U F flat).2.2 x hx live
  exact (light.2 A co).trans (Set.ncard_le_ncard (Set.inter_subset_inter_right _ sub))

end

section

variable [Fintype 𝕜]

/-- Partition the marked elements on the lightest cocircuit by
the scalar which cancels their reading. Each part has cardinality
at most the weight of a cocircuit in the hyperplane. -/
theorem coRestriction : CoRestriction 𝕜 := by
  intro E _ U F C D flat light B co
  obtain ⟨x,hx,sx⟩ := light.1.word flat
  obtain ⟨y,hy,sy⟩ := co.word light.1.flat
  let g (i : E) := y i / x i
  let part (a : 𝕜) := {i ∈ D ∩ C | g i = a}
  have bound (a : 𝕜) : (part a).ncard ≤ (D ∩ B).ncard := by
    let z := y - a • x
    have same (i : E) (hi : i ∈ F \ C) : z i = y i := by
      have hz : x i = 0 := by
        by_contra nz
        exact hi.2 (sx.subset ⟨hi.1,nz⟩)
      simp [z,hz]
    obtain ⟨e,he⟩ := co.nonempty
    have live := sy.symm.subset he
    have lo := light.le_word flat (U.sub_mem hy (U.smul_mem a hx))
      ⟨e,live.1.1,(same e live.1).trans_ne live.2⟩
    have sub : D ∩ activeOn F z ⊆ ((D ∩ C) \ part a) ∪ (D ∩ B) := by
      rintro i ⟨hd,hf,nz⟩
      by_cases h : i ∈ C
      · refine .inl ⟨⟨hd,h⟩,fun p ↦ nz ?_⟩
        exact sub_eq_zero.mpr ((div_eq_iff (sx.symm.subset h).2).mp p.2)
      exact .inr ⟨hd,sy.subset ⟨⟨hf,h⟩,(same i ⟨hf,h⟩).symm.trans_ne nz⟩⟩
    have le := lo.trans ((Set.ncard_le_ncard sub).trans (Set.ncard_union_le _ _))
    have count := Set.ncard_inter_add_ncard_sdiff_eq_ncard (D ∩ C) (part a)
    rw [Set.inter_eq_right.mpr (show part a ⊆ D ∩ C from fun _ h ↦ h.1)] at count
    omega
  have h := Finset.sum_le_sum (s := Finset.univ) (fun a _ ↦ bound a)
  have total : ∑ a : 𝕜, (part a).ncard = (D ∩ C).ncard := by
    have count (a : 𝕜) : (part a).ncard = ∑ i ∈ (D ∩ C).toFinset, if g i = a then 1 else 0 := by
      rw [Finset.sum_boole,Nat.cast_id,Set.ncard_eq_toFinset_card]
      congr 1
      ext
      simp [part]; tauto
    simp_rw [count]
    rw [Finset.sum_comm]
    simp; simpa using Loss.card (D ∩ C)
  rwa [total,sum_const,card_univ,smul_eq_mul] at h

end

section

variable {E : Type} [Fintype E] {U : Space 𝕜 E} {F C D : Set E}

theorem Cocut.rank_le (h : Cocut U F C) (flat : Flat U F) (rep : Simplifies U D) :
    rk U C ≤ (D ∩ C).ncard := by
  have sub : C ⊆ hull U (D ∩ C) := by
    intro i hi
    have live : ¬ ∀ x ∈ U, x i = 0 := by
      intro zero
      have inside := (mem_hull U (F \ C) i).mpr (fun x hx ↦ zero x hx.1)
      exact (h.flat.contains_hull Set.Subset.rfl inside).2 hi
    obtain ⟨e,he,same⟩ := (rep.cover i).resolve_left live
    have eq := same
    have mem := flat.contains_hull (Set.singleton_subset_iff.mpr (h.sub hi))
      (eq.symm.subset (sub_hull U {e} rfl))
    have ec : e ∈ C := by
      by_contra miss
      have inside := h.flat.contains_hull (Set.singleton_subset_iff.mpr ⟨mem,miss⟩)
        (eq.subset (sub_hull U {i} rfl))
      exact inside.2 hi
    exact hull_mono U (Set.singleton_subset_iff.mpr (show e ∈ D ∩ C from ⟨he,ec⟩))
      (eq.subset (sub_hull U {i} rfl))
  exact (Linking.mono U sub).trans ((rank_hull U _).trans_le (Capacity.card U _))

variable [Fintype 𝕜]

theorem coStart : CoStart 𝕜 := by
  intro E _ U F C D k flat rep light _
  have cut := light.1
  refine ⟨cut.rank_le flat rep,?_⟩
  obtain ⟨J,sub,_,span,dim⟩ := rank_extend U C (F \ C)
  rw [Set.union_sdiff_cancel cut.sub] at span
  have ind := Capacity.subadd U C J
  have card := Capacity.card U J
  have high := Height.pinned_rank U (sub.trans Set.sdiff_subset)
  have low := Height.pinned_rank U sub
  have rank := cut.rank
  refine ⟨J,sub,⟨Height.pinned_flat cut.flat sub, Height.pinned_flat flat
    (sub.trans Set.sdiff_subset), Set.sdiff_subset, by omega, ?_⟩, by omega⟩
  have diff : F \ (F \ C) = C := by
    ext i
    have := @cut.sub i
    simp only [Set.mem_sdiff]
    tauto
  rw [diff]
  have := Outside.pin_rank U J C
  omega

end

section

private theorem append_top {E : Type} {U : Space 𝕜 E} {G : ℕ → Set E} {t b : ℕ}
    {F : Set E} (lad : Ladder U G t) (low : b ≤ rk U (G 0)) (top : Layer U (G t) F) :
    ∃ G' : ℕ → Set E, Ladder U G' (t+1) ∧ b ≤ rk U (G' 0) ∧ G' (t+1) = F := by
  let G' (i : ℕ) := if i ≤ t then G i else F
  have eq (i : ℕ) (hi : i ≤ t) : G' i = G i := ite_eq_left hi
  have last : G' (t+1) = F := ite_eq_right (by omega)
  refine ⟨G',⟨?_,?_⟩,?_,last⟩
  · rw [eq 0 (Nat.zero_le _)]
    exact lad.start
  · intro i hi
    rw [eq i (by omega)]
    by_cases old : i < t
    · rw [eq (i+1) old]
      exact lad.step i old
    have : i = t := by omega
    rw [this,last]
    exact top
  · rw [eq 0 (Nat.zero_le _)]
    exact low

variable [Fintype 𝕜]

theorem tall_of_layer (h : CoLayer 𝕜) : Tall 𝕜 := by
  intro n k a t hn hk sparse
  induction t with
  | zero =>
    refine ⟨(n+1)^2,?_⟩
    intro E _ U F _ flat _ rank
    refine ⟨∅,Set.empty_subset _,fun _ ↦ F,?_⟩
    have eq : center U ∅ = U := by ext; simp [mem_center_iff]
    rw [eq]
    exact ⟨⟨flat,fun _ hi ↦ (Nat.not_lt_zero _ hi).elim⟩,rank,rfl⟩
  | succ t ih =>
    obtain ⟨r,ih⟩ := ih
    refine ⟨k * (1 + 2 ^ (Fintype.card 𝕜*a*k) * r) + 1,?_⟩
    intro E _ U F omitBoth flat heavy rank
    obtain ⟨J,H,sub,step,next,estimate⟩ := h n a k hn hk U F omitBoth flat
      (sparse U omitBoth F) (by omega) heavy
    have large : r ≤ rk (center U J) H := by
      by_contra! small
      have le := Nat.mul_le_mul_left k
        (Nat.add_le_add_left (Nat.mul_le_mul_left (2 ^ (Fintype.card 𝕜*a*k)) small.le) 1)
      exact (Nat.not_succ_le_self _) (rank.trans (estimate.trans le))
    obtain ⟨I,inside,G,lad,low,top⟩ := ih (center U J) H
      (paddedExclusion n U J omitBoth).1 step.low next large
    have eq : center U (J ∪ I) = center (center U J) I := by
      ext x
      simp only [mem_center_iff, Set.mem_union]
      grind
    refine ⟨J ∪ I,(Set.union_subset sub inside).trans step.sub,?_⟩
    rw [eq]
    exact append_top lad low (by rw [top]; exact Height.pinned_layer step inside)

end

section

variable [Fintype 𝕜]

theorem coLayer : CoLayer 𝕜 := by
  intro n a k _ hk E _ U F _ flat dens pos heavy
  obtain ⟨D,rep⟩ := representatives U
  obtain ⟨C,hC,minimal⟩ := Set.exists_min_image {C | Cocut U F C}
    (fun C ↦ (D ∩ C).ncard) (Set.toFinite _) ((coSupport U F flat).1 pos)
  have best : Lightest U F C D := ⟨hC,minimal⟩
  let H := F \ C
  obtain ⟨rank,J,sub,layer,base⟩ := coStart U F C D k flat rep best heavy
  have high := heavy C hC
  have large (B) (cut : Cocut U H B) : rk U F < Fintype.card 𝕜 * k * (D ∩ B).ncard := by
    refine high.trans_le ?_
    rw [mul_comm (Fintype.card 𝕜) k,mul_assoc]
    exact Nat.mul_le_mul_left _ (rank.trans (coRestriction U F C D flat best B cut))
  have budget : Fintype.card 𝕜*k * (D ∩ (H \ J)).ncard ≤ Fintype.card 𝕜*a*k * rk U F := by
    have count := Set.ncard_le_ncard (show D ∩ (H \ J) ⊆ D ∩ F from fun _ h ↦ ⟨h.1,h.2.1.1⟩)
    rw [reps_in_flat rep flat] at count
    refine (Nat.mul_le_mul_left _ (count.trans dens)).trans_eq ?_
    ring
  obtain ⟨A,hA,step,highA,bound⟩ := coPrune U F H J D k _ _ hk sub layer large budget
  refine ⟨A,H,hA,step,highA,high.le.trans (Nat.mul_le_mul_left k ?_)⟩
  rw [← base,layer.rise,add_comm]
  exact Nat.add_le_add le_rfl bound

theorem tall : Tall 𝕜 := tall_of_layer coLayer

theorem smallCocircuit : SmallCocircuit 𝕜 := by
  intro n k hn hk
  obtain ⟨a,_,bound⟩ := density (𝕜 := 𝕜) n hn
  obtain ⟨r,step⟩ := tall (𝕜 := 𝕜) n k a (Fintype.card 𝕜 ^ ((n+1)^2) + 1) hn hk bound
  refine ⟨r,?_⟩
  intro E _ U F excluded flat big
  by_contra! heavy
  obtain ⟨J,_,G,lad,h,_⟩ := step U F excluded flat heavy big
  exact (Nat.not_succ_le_self _) (layerBound n _ G _ (paddedExclusion n U J excluded).1 lad h)

end

section

namespace Compression

variable {E : Type} [Fintype E] {U : Space 𝕜 E} {A B I : Set E} {f : E}

theorem choose_mark (ne : A.Nonempty) (small : overlap U A B ≤ 1) :
    ∃ I ⊆ A, ∃ f ∈ A, rk U (B ∪ I) = rk U B + rk U I ∧ rk U (insert f I) = rk U A := by
  obtain ⟨I,sub,_,eq,ind⟩ := rank_extend U B A
  have free := Capacity.card U I
  have bd := Capacity.subadd U B I
  rw [Set.union_comm B A] at eq
  unfold overlap at small
  obtain ⟨J,js,_,span,dim⟩ := rank_extend U I A
  rw [Set.union_eq_self_of_subset_left sub] at span
  have one : J.Subsingleton := Set.ncard_le_one_iff_subsingleton.mp (by omega)
  obtain ⟨f,hf,only⟩ : ∃ f ∈ A, J ⊆ {f} := by
    rcases J.eq_empty_or_nonempty with rfl | ⟨f,hf⟩
    · exact ⟨ne.choose,ne.choose_spec,Set.empty_subset _⟩
    exact ⟨f,js hf,fun _ hi ↦ one hi hf⟩
  refine ⟨I,sub,f,hf,by omega,le_antisymm (Linking.mono U (Set.insert_subset hf sub)) ?_⟩
  rw [← span]
  exact Linking.mono U (Set.union_subset (Set.subset_insert _ _)
    (only.trans (Set.singleton_subset_iff.mpr (Set.mem_insert _ _))))

theorem pin_keep (ind : rk U (B ∪ I) = rk U B + rk U I) {X : Set E} (sub : X ⊆ B) :
    rk (center U I) X = rk U X := by
  have := rank_gain U I sub
  have := Capacity.subadd U X I
  have := Outside.pin_rank U I X
  omega

theorem pin_read (sub : I ⊆ A) (hf : f ∈ A) (span : rk U (insert f I) = rk U A)
    (Y : Set E) : rk (center U I) (insert f Y) + rk U I = rk U (A ∪ Y) := by
  rw [Outside.pin_rank, Set.insert_union, Set.union_comm Y, ← Set.insert_union]
  have incl := Set.insert_subset hf sub
  have := rank_gain U Y incl
  exact le_antisymm (Linking.mono U (Set.union_subset_union_left Y incl)) (by omega)

end Compression
end

section

namespace Compression

variable {E : Type} [Fintype E] {U : Space 𝕜 E} {S T C : Set E}

theorem retained (U : Space 𝕜 E) (sub : S ⊆ T) : rk (free U Tᶜ) S = rk U S := by
  have diff : S \ Tᶜ = S := by ext i; simp; exact fun h ↦ sub h
  have empty : S ∩ Tᶜ = ∅ :=
    Set.eq_empty_iff_forall_notMem.mpr fun _ h ↦ h.2 (sub h.1)
  rw [freeRank,diff,empty,Set.ncard_empty,add_zero]

theorem circuit_sub (h : Circuit (free U Tᶜ) C) : C ⊆ T := by
  by_contra miss
  obtain ⟨i,hi,out⟩ := Set.not_subset.mp miss
  have ss : C \ Tᶜ ⊂ C := ⟨Set.sdiff_subset,fun inc ↦ (inc hi).2 out⟩
  have dep := h.dep
  have ind := h.minimal _ ss
  have := Set.ncard_inter_add_ncard_sdiff_eq_ncard C Tᶜ
  rw [freeRank] at dep
  have keep : C \ Tᶜ ⊆ T := fun _ h ↦ not_not.mp h.2
  rw [retained U keep] at ind
  omega

theorem nullity_univ (U : Space 𝕜 E) (B : Set E) :
    nullity U B ≤ nullity U Set.univ := by
  have rank := Capacity.subadd U B (Set.univ \ B)
  rw [Set.union_sdiff_cancel (Set.subset_univ B)] at rank
  have count := Set.ncard_inter_add_ncard_sdiff_eq_ncard Set.univ B
  rw [Set.univ_inter] at count
  have := Capacity.card U (Set.univ \ B)
  unfold nullity
  omega

end Compression
open Compression

variable [Fintype 𝕜]

theorem compressMark : CompressMark 𝕜 := by
  intro E _ n U A B omitBoth ne _ small
  obtain ⟨I,sub,f,hf,ind,span⟩ := choose_mark ne small
  let V := free (center U I) (insert f B)ᶜ
  have keep (X : Set E) (sx : X ⊆ B) : rk V X = rk U X :=
    (retained _ (sx.trans (Set.subset_insert f B))).trans (pin_keep ind sx)
  have read (Y : Set E) (sy : Y ⊆ B) :
      rk V (insert f Y) + rk U I = rk U (A ∪ Y) := by
    rw [show rk V (insert f Y) = rk (center U I) (insert f Y) from
      retained _ (Set.insert_subset_insert sy)]
    exact pin_read sub hf span Y
  refine ⟨V,f,(paddedExclusion n _ _ (paddedExclusion n U I omitBoth).1).2,
    ⟨hf,keep,?_,?_⟩,?_⟩
  · intro X sx Y sy
    have l := read Y sy
    have r := read (X ∪ Y) (Set.union_subset sx sy)
    have comm : X ∪ (A ∪ Y) = A ∪ (X ∪ Y) := Set.union_left_comm _ _ _
    unfold overlap
    rw [keep X sx, Set.union_insert, comm]
    omega
  · intro C circuit avoid i hi
    exact (Set.mem_insert_iff.mp (circuit_sub circuit hi)).resolve_left
      (fun eq ↦ avoid (eq ▸ hi))
  · have eq : nullity U B = nullity V B := by
      unfold nullity
      rw [keep B Set.Subset.rfl]
    exact eq.trans_le (Compression.nullity_univ V B)

end

section

variable [Fintype 𝕜]

namespace Extract

variable {E : Type} [Fintype E] {U : Space 𝕜 E} {m : ℕ} {X Y Z : Set E}

def later (D : Fin m → Set E) (i : Fin m) : Set E :=
  {x | ∃ j, i < j ∧ x ∈ D j}

omit [Fintype 𝕜] in
theorem prepend (h : overlap U X (Y ∪ Z) = 0) (s : overlap U Y Z = 0) :
    overlap U Y (X ∪ Z) = 0 := by
  rw [overlap_zero_iff] at h s ⊢
  rw [Set.union_left_comm,h,s]
  have := Capacity.subadd U X Z
  have big := Capacity.subadd U Y (X ∪ Z)
  rw [Set.union_left_comm,h,s] at big
  omega

omit [Fintype 𝕜] in
/-- If each block is skew to those that follow it, insert the earlier blocks
one by one, retaining trivial overlap with the chosen block. -/
theorem others (D : Fin m → Set E) (sep : ∀ i, overlap U (D i) (later D i) = 0)
    (i : Fin m) (S : Set E) (sub : ∀ x ∈ S, ∃ j, j ≠ i ∧ x ∈ D j) :
    overlap U (D i) S = 0 := by
  let rest := fun k : ℕ ↦ {x | ∃ j : Fin m, k ≤ j.val ∧ j ≠ i ∧ x ∈ D j}
  have walk (d : ℕ) (hd : d ≤ i.val) : overlap U (D i) (rest (i.val-d)) = 0 := by
    induction d with
    | zero =>
      refine Nat.eq_zero_of_le_zero ((overlap_mono U Set.Subset.rfl ?_).trans_eq (sep i))
      rintro x ⟨j,hj,ne,hx⟩
      exact ⟨j,by omega,hx⟩
    | succ d ih =>
      let j : Fin m := ⟨i.val-(d+1),by omega⟩
      have je : j.val = i.val-(d+1) := rfl
      have ji : j < i := by omega
      have tail : D i ∪ rest (i.val-d) ⊆ later D j := by
        rintro x (hx|⟨l,hl,_,hx⟩)
        · exact ⟨i,ji,hx⟩
        exact ⟨l,by omega,hx⟩
      have start := Nat.eq_zero_of_le_zero
        ((overlap_mono U Set.Subset.rfl tail).trans_eq (sep j))
      have less : rest (i.val-(d+1)) ⊆ D j ∪ rest (i.val-d) := by
        rintro x ⟨l,hl,ne,hx⟩
        by_cases eq : l = j
        · exact .inl (eq ▸ hx)
        exact .inr ⟨l,by omega,ne,hx⟩
      exact Nat.eq_zero_of_le_zero ((overlap_mono U Set.Subset.rfl less).trans_eq
        (prepend start (ih (by omega))))
  have inc : S ⊆ rest (i.val-i.val) := by
    intro x hx
    obtain ⟨j,ne,mem⟩ := sub x hx
    exact ⟨j,by omega,ne,mem⟩
  exact Nat.eq_zero_of_le_zero ((overlap_mono U Set.Subset.rfl inc).trans_eq (walk _ le_rfl))

omit [Fintype 𝕜] in
theorem inside (A : Set E) (c : Circuit U X) :
    ∃ S ⊆ X, Circuit (center U A) S := by
  let F := {S | S ⊆ X ∧ rk (center U A) S < S.ncard}
  have dep : X ∈ F := by
    have := Outside.pin_rank U A X
    have := Capacity.subadd U X A
    have := c.dep
    exact ⟨Set.Subset.rfl,by omega⟩
  obtain ⟨S,⟨sub,lt⟩,least⟩ := Set.exists_min_image F Set.ncard F.toFinite ⟨X,dep⟩
  refine ⟨S,sub,lt,fun T strict ↦ le_antisymm (Capacity.card _ _) ?_⟩
  exact le_of_not_gt (fun h ↦ (Set.ncard_lt_ncard strict).not_ge
    (least T ⟨strict.1.trans sub,h⟩))

omit [Fintype 𝕜] in
theorem collect (A : Set E) (D : Fin m → Set E) (circ : ∀ i, Circuit U (D i))
    (apart : ∀ i j, i ≠ j → Disjoint (D i) (D j))
    (off : ∀ i, Disjoint A (D i))
    (sep : ∀ i, overlap (center U A) (D i) (later D i) = 0)
    (price : overlap U A (⋃₀ Set.range D) ≤ 1) :
    ∃ P : Set (Set E), P.ncard = m ∧ Blocks U A P := by
  choose S sub cyc using fun i ↦ inside A (circ i)
  have pair (i j : Fin m) (ne : i ≠ j) : Disjoint (S i) (S j) :=
    (apart i j ne).mono (sub i) (sub j)
  have inj : Function.Injective S := by
    intro i j eq
    by_contra ne
    obtain ⟨x,hx⟩ := (cyc i).nonempty
    exact Set.disjoint_left.mp (pair i j ne) hx (eq ▸ hx)
  refine ⟨Set.range S,by rw [Set.ncard_range_of_injective inj,Nat.card_fin],
    ⟨⟨?_,?_⟩,?_,?_,?_,?_⟩⟩
  · rintro _ ⟨i,rfl⟩
    exact (cyc i).nonempty
  · rintro _ ⟨i,rfl⟩ _ ⟨j,rfl⟩ ne
    exact pair i j (fun eq ↦ ne (congrArg S eq))
  · apply Set.disjoint_left.mpr
    rintro x hx ⟨_,⟨i,rfl⟩,hi⟩
    exact Set.disjoint_left.mp (off i) hx (sub i hi)
  · rintro _ ⟨i,rfl⟩
    exact cyc i
  · rintro _ ⟨i,rfl⟩
    refine Nat.eq_zero_of_le_zero ((Capacity.mono_left _ _ (sub i)).trans_eq
      (others D sep i _ ?_))
    rintro x ⟨_,⟨⟨j,rfl⟩,ne⟩,hx⟩
    exact ⟨j,fun eq ↦ ne (congrArg S eq),sub j hx⟩
  · refine (overlap_mono U Set.Subset.rfl ?_).trans price
    rintro x ⟨_,⟨i,rfl⟩,hi⟩
    exact ⟨D i,⟨i,rfl⟩,sub i hi⟩

end Extract
end

section

namespace Extract

variable {E : Type} [Fintype E] {U : Space 𝕜 E} {m d : ℕ} {C : ℕ → Set E} {e : E}

theorem split (h : Ordered U C e d) (i : ℕ) (hi : i ≤ d) :
    overlap U (band C 0 i) (band C i d) ≤ 1 :=
  (overlap_mono U Set.Subset.rfl (Set.subset_insert _ _)).trans (h.split _ hi)

/-- With no interaction at distance m, take every m-th circuit. -/
theorem spaced (h : Ordered U C e d) (pos : 1 ≤ m) (size : d = 1 + (m-1)*m)
    (far : ∀ i < d, overlap U (C i) (band C (i+m) d) = 0) :
    ∃ P : Set (Set E), P.ncard = m ∧ Blocks U ∅ P := by
  let D := fun i : Fin m ↦ C (i.val*m)
  have top (i : Fin m) : i.val*m < d := by
    have := Nat.mul_le_mul_right m (show i.val ≤ m-1 by omega)
    omega
  refine collect ∅ D (fun i ↦ h.circuit _ (top i)) ?_ (fun _ ↦ disjoint_bot_left) ?_ ?_
  · intro i j ne
    apply h.apart _ (top i) _ (top j)
    exact fun eq ↦ ne (Fin.ext (Nat.eq_of_mul_eq_mul_right pos eq))
  · intro i
    have tail : later D i ⊆ band C (i.val*m+m) d := by
      rintro x ⟨j,gt,hx⟩
      have step := Nat.mul_le_mul_right m (show i.val+1 ≤ j.val from gt)
      rw [Nat.succ_mul] at step
      exact ⟨_,step,top j,hx⟩
    have zero : overlap U (D i) (later D i) = 0 :=
      Nat.eq_zero_of_le_zero ((overlap_mono U Set.Subset.rfl tail).trans_eq (far _ (top i)))
    have pin := overlap_pin U (D i) (later D i) ∅
    rw [Set.empty_union,zero] at pin
    omega
  rw [overlap_comm]
  exact (overlap_right _ _ _).trans ((rank_empty U).le.trans (Nat.zero_le _))

/-- If C i sees the distant tail, it uses up the one dimension of every
intervening cut. Pinning C i leaves the next m circuits mutually skew. -/
theorem consecutive (h : Ordered U C e d) {i : ℕ} (hi : i < d)
    (hit : overlap U (C i) (band C (i+m) d) ≠ 0) :
    ∃ P : Set (Set E), P.ncard = m ∧ Blocks U (C i) P := by
  have top : i+m < d := by
    by_contra! le
    rw [band_nil C le] at hit
    exact hit (Nat.eq_zero_of_le_zero ((overlap_right _ _ _).trans_eq (rank_empty U)))
  let idx := fun j : Fin m ↦ i+1+j.val
  let D := fun j ↦ C (idx j)
  have bounds (j : Fin m) : i < idx j ∧ idx j ≤ i+m := by unfold idx; omega
  have inside (j) : idx j < d := (bounds j).2.trans_lt top
  refine collect (C i) D (fun j ↦ h.circuit _ (inside j)) ?_ ?_ ?_ ?_
  · intro j k ne
    apply h.apart _ (inside j) _ (inside k)
    unfold idx
    omega
  · exact fun j ↦ h.apart _ hi _ (inside j) (bounds j).1.ne
  · intro j
    by_cases last : i+m ≤ idx j
    · have nil : later D j = ∅ := by
        apply Set.eq_empty_of_forall_notMem
        rintro x ⟨k,gt,_⟩
        have := (bounds k).2
        unfold idx at last this
        omega
      rw [nil]
      exact Nat.eq_zero_of_le_zero ((overlap_right _ _ _).trans_eq (rank_empty _))
    let b := idx j + 1
    have between : b ≤ i+m := by unfold b; omega
    have lo := (bounds j).1
    have left : C i ∪ D j ⊆ band C 0 b :=
      Set.union_subset (in_band (Nat.zero_le _) (lo.trans (Nat.lt_succ_self _)))
        (in_band (Nat.zero_le _) (Nat.lt_succ_self _))
    have right : later D j ⊆ band C b d := by
      rintro x ⟨k,gt,hx⟩
      exact ⟨idx k,by unfold b idx; omega,inside k,hx⟩
    have upper := (overlap_mono U left Set.Subset.rfl).trans
      (split h b (between.trans top.le))
    have lower := overlap_mono U (show C i ⊆ C i from Set.Subset.rfl)
      (band_subset (C := C) (b := d) between le_rfl)
    have pin := overlap_pin U (D j) (band C b d) (C i)
    exact Nat.eq_zero_of_le_zero
      ((overlap_mono (center U (C i)) Set.Subset.rfl right).trans (by omega))
  · have right : ⋃₀ Set.range D ⊆ band C (i+1) d := by
      rintro x ⟨_,⟨j,rfl⟩,hx⟩
      exact ⟨_,(bounds j).1,inside j,hx⟩
    exact (overlap_mono U (in_band (Nat.zero_le _) (Nat.lt_succ_self i)) right).trans
      (split h (i+1) hi)

end Extract

variable [Fintype 𝕜]

theorem extractBlocks : ExtractBlocks 𝕜 := by
  intro E _ U C e m pos h
  let d := 1 + (m-1)*m
  by_cases far : ∀ i < d, overlap U (C i) (band C (i+m) d) = 0
  · exact ⟨∅,Extract.spaced h pos rfl far⟩
  push Not at far
  obtain ⟨i,hi,hit⟩ := far
  exact ⟨C i,Extract.consecutive h hi hit⟩

end

section

variable [Fintype 𝕜]

variable {E : Type} {U V : Space 𝕜 E} {A B X D : Set E} {e f : E} {C : ℕ → Set E} {d j : ℕ}

omit [Fintype 𝕜] in
theorem Compresses.lift (h : Compresses U V A B f) (c : Circuit V X) (avoid : f ∉ X) :
    Circuit U X := by
  have sub := h.off X c avoid
  refine ⟨by rw [← h.keep X sub]; exact c.dep,fun Y hy ↦ ?_⟩
  rw [← h.keep Y (hy.1.trans sub)]
  exact c.minimal Y hy

def appendAt (C : ℕ → Set E) (d : ℕ) (D : Set E) : ℕ → Set E :=
  fun i ↦ if i < d then C i else D

theorem early_band (C : ℕ → Set E) (D : Set E) (h : j ≤ d) :
    band (appendAt C d D) 0 j = band C 0 j := by
  ext x
  constructor
  · rintro ⟨i,lo,hi,hx⟩
    exact ⟨i,lo,hi,by simpa [appendAt,hi.trans_le h] using hx⟩
  · rintro ⟨i,lo,hi,hx⟩
    exact ⟨i,lo,hi,by simpa [appendAt,hi.trans_le h] using hx⟩

theorem late_band (C : ℕ → Set E) (D : Set E) (h : j ≤ d) :
    band (appendAt C d D) j (d+1) = D ∪ band C j d := by
  ext x
  constructor
  · rintro ⟨i,lo,hi,hx⟩
    by_cases lt : i < d
    · exact Or.inr ⟨i,lo,lt,by simpa [appendAt,lt] using hx⟩
    · exact Or.inl (by simpa [appendAt,lt] using hx)
  · rintro (hx|⟨i,lo,hi,hx⟩)
    · exact ⟨d,h,Nat.lt_succ_self d,by simpa [appendAt] using hx⟩
    · exact ⟨i,lo,Nat.lt_succ_of_lt hi,by simpa [appendAt,hi] using hx⟩

theorem appendMarked : AppendMarked 𝕜 := by
  intro E _ U V C D B e f d old circ avoid dis h
  have sub (i) (hi : i < d) := h.off _ (old.circuit i hi) (old.avoid i hi)
  have sep (i) (hi : i < d) : Disjoint D (C i) :=
    dis.mono (Set.subset_insert _ _) (sub i hi)
  have inside {a b : ℕ} (hb : b ≤ d) : band C a b ⊆ B := by
    rintro x ⟨i,_,hi,hx⟩
    exact sub i (hi.trans_le hb) hx
  refine ⟨appendAt C d D,?_,?_,?_,?_⟩
  · intro i hi
    unfold appendAt
    split
    · exact h.lift (old.circuit i ‹_›) (old.avoid i ‹_›)
    · exact circ
  · intro i hi j hj neq
    unfold appendAt
    split <;> split
    · exact old.apart i ‹_› j ‹_› neq
    · exact (sep i ‹_›).symm
    · exact sep j ‹_›
    · omega
  · intro i _
    unfold appendAt
    split
    · exact fun he ↦ Set.disjoint_left.mp dis (Set.mem_insert _ _) (sub i ‹_› he)
    · exact avoid
  · intro j hj
    rcases lt_or_eq_of_le hj with lt|rfl
    · have le : j ≤ d := Nat.le_of_lt_succ lt
      rw [early_band C D le,late_band C D le,← Set.insert_union,
        ← h.read _ (inside le) _ (inside le_rfl)]
      exact old.split j le
    · rw [band_nil _ le_rfl,show insert e (∅ : Set E) = {e} by ext; simp]
      exact (overlap_right _ _ _).trans ((Capacity.card _ _).trans_eq (Set.ncard_singleton _))

end

section

/-- The circuit already accounts for at least one unit of nullity, offsetting
the possible rank lost by pinning the marked coordinate in the dual. -/
theorem Circuit.overlap_insert {E : Type} [Fintype E] {U : Space 𝕜 E} {C : Set E}
    (h : Circuit U C) (e : E) :
    overlap U (insert e C) (insert e C)ᶜ ≤ rk (center (Binary.dual U) {e}) C := by
  have pin := Outside.pin_rank (Binary.dual U) {e} C
  rw [Set.union_comm,Set.singleton_union] at pin
  have one := Capacity.card (Binary.dual U) {e}
  rw [Set.ncard_singleton] at one
  have := overlap_add_nullity U (insert e C)
  have := (h.nullity_insert e).1
  omega

variable [Fintype 𝕜]

/-- GGW (2007), Corollary 3.4 and Lemma 3.7. The overlap bound is
enough here, since the next step counts points after contraction. -/
theorem selectCircuit : SelectCircuit 𝕜 := by
  intro n k hn hk
  obtain ⟨r,small⟩ := smallCocircuit (𝕜 := 𝕜) n k hn hk
  refine ⟨r+1,?_⟩
  intro E _ U e excluded big
  let V := center (Binary.dual U) {e}
  have total : rk V Set.univ + rk (Binary.dual U) {e} = nullity U Set.univ := by
    rw [nullity_univ]
    exact Height.pinned_rank _ (Set.subset_univ _)
  have one := Capacity.card (Binary.dual U) {e}
  rw [Set.ncard_singleton] at one
  have flat : Flat V Set.univ :=
    Set.Subset.antisymm (Set.subset_univ _) (sub_hull V Set.univ)
  obtain ⟨C,cut,le⟩ := small V Set.univ
    (paddedExclusion n (Binary.dual U) {e} excluded.dual).1 flat (by omega)
  obtain ⟨lift,off⟩ := cut.unpin (Set.subset_univ _)
  have h := (circuitDual U C).mpr lift
  refine ⟨C,h,fun hit ↦ (off hit).2 rfl,(h.nullity_insert e).2,?_⟩
  exact (Nat.mul_le_mul_left k (h.overlap_insert e)).trans (le.trans (by omega))

end

section

variable [Fintype 𝕜]

namespace Sparse

variable {E : Type} [Fintype E]

omit [Fintype 𝕜] in
/-- Cover the labels by the rank-one flats and one additional flat for loops. -/
theorem group (V : Space 𝕜 E) (D : Set E) (a : ℕ)
    (many : (pts V D + 1) * a < D.ncard) :
    ∃ S ⊆ D, a < S.ncard ∧ rk V S ≤ 1 := by
  let G := insert (hull V ∅) (Points V D)
  let part := fun P : Set E ↦ (D ∩ P).toFinset
  have cover : D.toFinset ⊆ G.toFinset.biUnion part := by
    intro i hi
    have id := Set.mem_toFinset.mp hi
    by_cases loop : i ∈ hull V ∅
    · exact mem_biUnion.mpr ⟨_,Set.mem_toFinset.mpr (Set.mem_insert _ _),
        Set.mem_toFinset.mpr ⟨id,loop⟩⟩
    exact mem_biUnion.mpr ⟨_,Set.mem_toFinset.mpr (Set.mem_insert_of_mem _
      (singleton_point (sub_hull V D id) loop)),Set.mem_toFinset.mpr ⟨id,sub_hull V {i} rfl⟩⟩
  by_contra! small
  have limit (P : Set E) (hp : P ∈ G.toFinset) : (part P).card ≤ a := by
    have low : rk V P ≤ 1 := by
      rcases Set.mem_toFinset.mp hp with rfl | point
      · rw [rank_hull,rank_empty]
        omega
      exact point.2.1.le
    change (D ∩ P).toFinset.card ≤ a
    rw [Set.toFinset_card,← Nat.card_eq_fintype_card,Nat.card_coe_set_eq]
    exact le_of_not_gt (fun gt ↦ (small _ Set.inter_subset_left gt).not_ge
      ((Linking.mono V Set.inter_subset_right).trans low))
  have bound := (card_le_card cover).trans (card_biUnion_le_card_mul G.toFinset part a limit)
  simp only [Set.toFinset_card,← Nat.card_eq_fintype_card,Nat.card_coe_set_eq] at bound
  have size : G.ncard ≤ pts V D + 1 := Set.ncard_insert_le _ _
  exact many.not_ge (bound.trans (Nat.mul_le_mul_right _ size))

theorem enough {a α p r u d : ℕ} (big : 4 * (a+1) ≤ u) (small : 4 * α * (a+1) * r ≤ u)
    (bound : p ≤ α * r) (count : u ≤ d + 2) :
    (p+1)*a < d := by
  have scaled : 4 * (α*r*(a+1)) ≤ u := by
    rw [show 4 * (α*r*(a+1)) = 4 * α * (a+1) * r by ring]
    exact small
  have le := Nat.mul_le_mul_right (a+1) bound
  rw [Nat.mul_succ p] at le
  rw [Nat.add_mul,one_mul]
  omega

end Sparse

/-- GGW (2007), Lemmas 3.6 and 3.7. After extending the marked set
by an independent set, retain a large class of rank at most one. -/
theorem sparseSuffix : SparseSuffix 𝕜 := by
  intro n a hn
  obtain ⟨α,pos,linear⟩ := density (𝕜 := 𝕜) n hn
  refine ⟨4*α*(a+1),?_,?_⟩
  · have := Nat.mul_le_mul_left (4*α) (show 1 ≤ a+1 by omega)
    omega
  intro E _ U A excluded big few small
  obtain ⟨J,sub,off,full,ind⟩ := rank_extend U A Aᶜ
  rw [Set.union_compl_self] at full
  have jr : rk U J = J.ncard := by
    have := Capacity.card U J
    have := Capacity.subadd U A J
    omega
  let D := (A ∪ J)ᶜ
  have count : nullity U Set.univ ≤ D.ncard + 2 := by
    have c := Set.ncard_add_ncard_compl (A ∪ J)
    rw [Set.ncard_union_eq off] at c
    unfold nullity at few ⊢
    rw [Set.ncard_univ]
    unfold D
    omega
  have rank : rk (center U J) D ≤ overlap U A Aᶜ := by
    have ds : D ⊆ Aᶜ := fun _ hi ha ↦ hi (Or.inl ha)
    have := Linking.mono (center U J) ds
    have eq := Outside.pin_rank U J Aᶜ
    rw [Set.union_eq_self_of_subset_right sub] at eq
    rw [overlap,Set.union_compl_self]
    omega
  have bound := (linear (center U J) (paddedExclusion n U J excluded).1 D).trans
    (Nat.mul_le_mul_left α rank)
  obtain ⟨S,inside,many,low⟩ := Sparse.group _ _ _ (Sparse.enough big small bound count)
  have dis : Disjoint (A ∪ J) S := Set.disjoint_left.mpr (fun _ h hs ↦ inside hs h)
  obtain ⟨asub,jsub⟩ := Set.disjoint_union_left.mp dis
  refine ⟨J ∪ S,Set.disjoint_union_right.mpr ⟨off,asub⟩,?_⟩
  have pin := Outside.pin_rank U J S
  rw [Set.union_comm] at pin
  have lo := Linking.mono U (show A ∪ J ⊆ A ∪ J ∪ S from Set.subset_union_left)
  rw [nullity,Set.ncard_union_eq jsub,overlap,← Set.union_assoc]
  omega

end

section

variable [Fintype 𝕜]

/-- GGW (2007), Corollary 3.8. Compress one circuit at a time, keeping
the overlap of each initial segment with the rest at most one. -/
theorem orderedCircuits : OrderedCircuits 𝕜 := by
  intro n d hn
  induction d with
  | zero =>
    refine ⟨0,fun U e _ _ ↦ ⟨fun _ ↦ ∅,by
      refine ⟨by simp,by simp,by simp,?_⟩
      intro j hj
      rw [band_nil _ (Nat.zero_le _)]
      exact (overlap_right _ _ _).trans ((Capacity.card _ _).trans (by simp))⟩⟩
  | succ d ih =>
    obtain ⟨a,prev⟩ := ih
    obtain ⟨k,hk,sparse⟩ := sparseSuffix (𝕜 := 𝕜) n a hn
    obtain ⟨r,select⟩ := selectCircuit (𝕜 := 𝕜) n k hn hk
    refine ⟨max r (4*(a+1)),?_⟩
    intro E _ U e exc big
    obtain ⟨C,circ,avoid,low,small⟩ := select U e exc (le_of_max_le_left big)
    obtain ⟨B,dis,large,thin⟩ := sparse U (insert e C) exc (le_of_max_le_right big) low small
    obtain ⟨V,f,omits,h,wide⟩ :=
      compressMark n U (insert e C) B exc (Set.insert_nonempty _ _) dis thin
    obtain ⟨L,list⟩ := prev V f omits (large.trans wide)
    exact appendMarked U V L C B e f d list circ avoid dis h

end

section

variable [Fintype 𝕜]

/-- GGW (2007), Theorem 3.5. From the ordered circuits extract blocks
of equal rank loss, then take them as the strands of a bundle. -/
theorem bundleExtraction : BundleExtraction 𝕜 := by
  intro n d hn hd
  let m := 2*d - 1
  obtain ⟨r,order⟩ := orderedCircuits (𝕜 := 𝕜) n (1 + (m-1)*m) hn
  refine ⟨r+1,by omega,?_⟩
  intro E _ U exc big
  have pos : 0 < (Set.univ : Set E).ncard := by unfold nullity at big; omega
  obtain ⟨e,_⟩ := (Set.ncard_pos (Set.toFinite _)).mp pos
  obtain ⟨C,h⟩ := order U e exc (by omega)
  obtain ⟨A,P,size,p⟩ := extractBlocks U C e m (by unfold m; omega) h
  obtain ⟨Q,_,count,b,ε,_,same⟩ := levelBlocks U A P d p (by unfold m at size; omega)
  exact ⟨Q,count,blockBundle U A Q ε b same⟩

end

section

variable [Fintype 𝕜]

variable {E : Type}

def copies (V : Space 𝕜 E) (e : E) := {i : E | ∀ x ∈ V, x i = x e}

def thick (V : Space 𝕜 E) (h : ℕ) := {e : E | h ≤ (copies V e).ncard}

/-- The long classes in the dual of every restriction have bounded joint
rank. Including copies of the zero column makes no contribution to rank. -/
def Thin [Fintype E] (U : Space 𝕜 E) (d h : ℕ) : Prop :=
  ∀ D, rk (center (Binary.dual U) D) (thick (center (Binary.dual U) D) h) ≤ d

def Trim (U : Space 𝕜 E) (d h : ℕ) : Prop :=
  ∀ A S : Set E, Disjoint A S →
    ∃ Y ⊆ S, Y.ncard ≤ h * Fintype.card 𝕜 ^ nullity (center U A) S ∧
      nullity (center U A) S ≤ nullity (center U A) Y + d

def CoordinateCount (𝕜 : Type) [Field 𝕜] [Fintype 𝕜] : Prop :=
  ∀ {E : Type} [Fintype E] (V : Space 𝕜 E) (S : Set E) (h : ℕ),
    (S \ thick V h).ncard ≤ h * Fintype.card 𝕜 ^ rk V S

def ProjectedNullity (𝕜 : Type) [Field 𝕜] [Fintype 𝕜] : Prop :=
  ∀ {E : Type} [Fintype E] (U : Space 𝕜 E) (A S : Set E), Disjoint A S →
    nullity (center U A) S = rk (center (Binary.dual U) (A ∪ S)ᶜ) S

def Trimming (𝕜 : Type) [Field 𝕜] [Fintype 𝕜] : Prop :=
  ∀ {E : Type} [Fintype E] (U : Space 𝕜 E) (d h : ℕ), Thin U d h → Trim U d h

def LongBundle (𝕜 : Type) [Field 𝕜] [Fintype 𝕜] : Prop :=
  ∀ n l : ℕ, 4 ≤ n → 1 ≤ l → ∃ d : ℕ, 1 ≤ d ∧
    ∀ {E : Type} [Fintype E] (U : Space 𝕜 E) (h : ℕ), 1 ≤ h →
      OmitBoth n U → ¬ Thin U d h →
      ∃ P : Set (Set E), P.ncard = l ∧ Bundle U P ∧ ∀ C ∈ P, h ≤ C.ncard

end

section

variable [Fintype 𝕜]

variable {E : Type}

def ShortLink (𝕜 : Type) [Field 𝕜] [Fintype 𝕜] : Prop :=
  ∀ {E : Type} [Fintype E] (U : Space 𝕜 E) (S T : Set E) (p d h : ℕ),
    Trim U d h → S.ncard = p → Disjoint S T → Connects U S T p →
    ∃ J : Set E, J.ncard ≤ h * Fintype.card 𝕜 ^ p ∧
      ∀ D, Disjoint (S ∪ T ∪ J) D → Connects (free U D) S T (p-d)

def SmallSample (𝕜 : Type) [Field 𝕜] [Fintype 𝕜] : Prop :=
  ∀ {E : Type} [Fintype E] (U : Space 𝕜 E) (T W : Set E) (p d h : ℕ),
    Trim U d h → FullyLinked U T → W ⊆ T → W.ncard = 3*p →
    ∃ X : Set E, X.ncard ≤ 3*p + 2^(6*p) * (h * Fintype.card 𝕜 ^ p) ∧ W ⊆ X ∧
      Balanced (free U Xᶜ) W p (p-d)

def FreshCircuit (𝕜 : Type) [Field 𝕜] [Fintype 𝕜] : Prop :=
  ∀ d h a m : ℕ, ∃ b : ℕ,
    ∀ {E : Type} [Fintype E] (U : Space 𝕜 E) (T H : Set E),
      Trim U d h → FullyLinked U T → b ≤ T.ncard → H.ncard ≤ a →
      ∃ C : Set E, Circuit U C ∧ Disjoint H C ∧ m < C.ncard ∧ C.ncard ≤ b

def Seal (𝕜 : Type) [Field 𝕜] [Fintype 𝕜] : Prop :=
  ∀ {E : Type} [Fintype E] (U : Space 𝕜 E) (D Y : Set E) (d h : ℕ),
    Trim (Binary.dual U) d h → Disjoint D Y →
    ∃ B : Set E, Disjoint (D ∪ Y) B ∧ B.ncard ≤ h * Fintype.card 𝕜 ^ Y.ncard ∧
      cutOrder (free U (D ∪ B)) Y ≤ d

end

section

variable [Fintype 𝕜]

variable {E : Type}

structure Reserved [Fintype E] (U : Space 𝕜 E) (P : Set (Set E)) (D : Set E) (m d : ℕ) : Prop
    extends Pieces P where
  off : Disjoint D (⋃₀ P)
  circuit : ∀ C ∈ P, Circuit U C
  big : ∀ C ∈ P, m < C.ncard
  joint : cutOrder (free U D) (⋃₀ P) ≤ d
  localCut : ∀ C ∈ P, cutOrder (free U D) C ≤ 2*d

def ReserveMany (𝕜 : Type) [Field 𝕜] [Fintype 𝕜] : Prop :=
  ∀ d h m l : ℕ, ∃ b : ℕ, ∀ {E : Type} [Fintype E] (U : Space 𝕜 E) (T : Set E),
    Trim U d h → Trim (Binary.dual U) d h → FullyLinked U T → b ≤ T.ncard →
    ∃ P : Set (Set E), ∃ D : Set E, P.ncard = l ∧ Reserved U P D m d ∧
      (D ∪ ⋃₀ P).ncard ≤ b

def CountReserved (𝕜 : Type) [Field 𝕜] [Fintype 𝕜] : Prop :=
  ∀ {E : Type} [Fintype E] (U : Space 𝕜 E) (P : Set (Set E)) (D : Set E) (d h : ℕ),
    Thin U d h → Reserved U P D (h * Fintype.card 𝕜 ^ (2*d+1)) d → P.ncard ≤ d

def ForceBundle (𝕜 : Type) [Field 𝕜] [Fintype 𝕜] : Prop :=
  ∀ n l h : ℕ, 4 ≤ n → 1 ≤ l → 1 ≤ h → ∃ b : ℕ,
    ∀ {E : Type} [Fintype E] (U : Space 𝕜 E) (T : Set E),
      OmitBoth n U → FullyLinked U T → b ≤ T.ncard →
      ∃ V : Space 𝕜 E, (V = U ∨ V = Binary.dual U) ∧
      ∃ P : Set (Set E), P.ncard = l ∧ Bundle V P ∧ ∀ C ∈ P, h ≤ C.ncard

end

section

namespace Sample

variable {E : Type} [Fintype E] {U : Space 𝕜 E} {S T J D : Set E}

theorem retained (U : Space 𝕜 E) (dis : Disjoint S D) : rk (free U D) S = rk U S := by
  have eq : S \ D = S := Set.Subset.antisymm Set.sdiff_subset fun i hi ↦
    ⟨hi,Set.disjoint_left.mp dis hi⟩
  rw [freeRank,eq,Set.disjoint_iff_inter_eq_empty.mp dis,Set.ncard_empty,add_zero]

theorem retained_pin (U : Space 𝕜 E) (dis : Disjoint (S ∪ J) D) :
    rk (center (free U D) J) S = rk (center U J) S := by
  have l := Outside.pin_rank (free U D) J S
  have r := Outside.pin_rank U J S
  rw [retained U dis,retained U (dis.mono_left Set.subset_union_right)] at l
  omega

theorem retained_capacity (U : Space 𝕜 E) (dis : Disjoint (S ∪ T ∪ J) D) :
    capacity (free U D) S T J = capacity U S T J := by
  have left : Disjoint (S ∪ J) D :=
    dis.mono_left (Set.union_subset_union_left _ Set.subset_union_left)
  have right : Disjoint (T ∪ J) D :=
    dis.mono_left (Set.union_subset_union_left _ Set.subset_union_right)
  rw [capacity,overlap,retained_pin U left,retained_pin U right,retained_pin U dis]
  rfl

theorem capacity_le (U : Space 𝕜 E) (S T J : Set E) : capacity U S T J ≤ S.ncard := by
  rw [capacity,overlap_comm]
  exact (overlap_right _ _ _).trans (Capacity.card _ _)

end Sample

variable [Fintype 𝕜]

theorem shortLink : ShortLink 𝕜 := by
  intro E _ U S T p d h trim size dis con
  obtain ⟨J,link,cap⟩ := maximumLink U S T p dis con
  have exactCap := le_antisymm ((Sample.capacity_le U S T J).trans_eq size) cap
  have null : nullity (center U (S ∪ T)) J ≤ p := by
    rw [link.formula] at exactCap
    omega
  obtain ⟨Y,sub,small,bound⟩ := trim (S ∪ T) J link.off
  refine ⟨Y,small.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right Fintype.card_pos null)),?_⟩
  intro D away A sa at'
  have low := connects_capacity (free U D) S T Y A sa at'
  rw [Sample.retained_capacity U away,(link.subset sub).formula] at low
  rw [link.formula] at cap
  omega

end

section

variable [Fintype 𝕜]

namespace Sample

variable {E : Type} [Fintype E] {U : Space 𝕜 E} {W T S R : Set E} {p d h : ℕ}

omit [Fintype 𝕜] in
theorem connects (linked : FullyLinked U T) (s : S ⊆ T) (r : R ⊆ T)
    (ls : p ≤ S.ncard) (lr : p ≤ R.ncard) : Connects U S R p := by
  intro A sub dis
  have left : S ⊆ T ∩ A := Set.subset_inter s sub
  have right : R ⊆ T \ A := fun i hi ↦ ⟨r hi,Set.disjoint_left.mp dis.symm hi⟩
  have order := linked A
  rw [Nat.card_coe_set_eq,Nat.card_coe_set_eq] at order
  exact (le_min (ls.trans (Set.ncard_le_ncard left)) (lr.trans (Set.ncard_le_ncard right))).trans order

/-- The link only depends on the partition induced on the sample, so the
same choice works for every cut inducing this partition. -/
theorem one (trim : Trim U d h) (linked : FullyLinked U T) (w : W ⊆ T) (p : ℕ) (A : Set E) :
    ∃ J : Set E, J.ncard ≤ h * Fintype.card 𝕜 ^ p ∧
      (A ⊆ W → p ≤ A.ncard → p ≤ (W \ A).ncard →
        ∀ D, Disjoint (W ∪ J) D → Connects (free U D) A (W \ A) (p-d)) := by
  by_cases ok : A ⊆ W ∧ p ≤ A.ncard ∧ p ≤ (W \ A).ncard
  · obtain ⟨S,sub,size⟩ := Set.exists_subset_card_eq ok.2.1
    have dis : Disjoint S (W \ A) := Set.disjoint_left.mpr fun _ hs h ↦ h.2 (sub hs)
    have con := connects linked (sub.trans (ok.1.trans w)) (Set.sdiff_subset.trans w)
      size.ge ok.2.2
    obtain ⟨J,small,keep⟩ := shortLink U S (W \ A) p d h trim size dis con
    refine ⟨J,small,fun _ _ _ D away X ax sep ↦ ?_⟩
    have inc : S ∪ (W \ A) ⊆ W := Set.union_subset (sub.trans ok.1) Set.sdiff_subset
    exact keep D (away.mono_left (Set.union_subset_union_left _ inc)) X (sub.trans ax) sep
  exact ⟨∅,by simp,fun a l r ↦ (ok ⟨a,l,r⟩).elim⟩

end Sample

theorem smallSample : SmallSample 𝕜 := by
  intro E _ U T W p d h trim linked w size
  choose J small keep using Sample.one trim linked w p
  let part := fun A : Finset E ↦ (J (A : Set E)).toFinset
  let arena := W.toFinset.powerset.biUnion part
  let X := W ∪ (arena : Set E)
  have limit (A) (_ : A ∈ W.toFinset.powerset) : (part A).card ≤ h * Fintype.card 𝕜 ^ p := by
    unfold part
    rw [Set.toFinset_card,← Nat.card_eq_fintype_card,Nat.card_coe_set_eq]
    exact small _
  have cost : arena.card ≤ 2^(6*p) * (h * Fintype.card 𝕜 ^ p) := by
    refine (card_biUnion_le_card_mul _ _ _ limit).trans (Nat.mul_le_mul_right _ ?_)
    rw [card_powerset,Set.toFinset_card,← Nat.card_eq_fintype_card,Nat.card_coe_set_eq,size]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  refine ⟨X,?_,Set.subset_union_left,?_⟩
  · apply (Set.ncard_union_le _ _).trans
    rw [size,Set.ncard_coe_finset]
    exact Nat.add_le_add_left cost _
  intro A left right
  have sub : W ∩ A ⊆ W := Set.inter_subset_left
  have inc : J (W ∩ A) ⊆ (arena : Set E) := by
    intro i hi
    apply mem_biUnion.mpr
    refine ⟨(W ∩ A).toFinset,mem_powerset.mpr (Set.toFinset_subset_toFinset.mpr sub),?_⟩
    simpa [part] using hi
  have off : Disjoint (W ∪ J (W ∩ A)) Xᶜ :=
    Set.disjoint_left.mpr fun _ mem out ↦ out (Set.union_subset_union_right W inc mem)
  have diff : W \ (W ∩ A) = W \ A := by ext; simp
  apply keep (W ∩ A) sub left (by rwa [diff]) _ off A Set.inter_subset_right
  rw [diff]
  exact Set.disjoint_left.mpr fun _ a h ↦ h.2 a

end

section

variable [Fintype 𝕜]

namespace Series

variable {E : Type} [Fintype E] {U V : Space 𝕜 E} {P : Set (Set E)}
    {C D S : Set E} {i : E}

theorem partners (many : 3 ≤ P.ncard) (C : Set E) :
    ∃ A ∈ P, ∃ B ∈ P, C ≠ A ∧ C ≠ B ∧ A ≠ B := by
  have one : ¬ P ⊆ {C} := by
    intro sub
    have := Set.ncard_le_ncard sub
    rw [Set.ncard_singleton] at this
    omega
  obtain ⟨A,a,out⟩ := Set.not_subset.mp one
  have ca : C ≠ A := Ne.symm out
  have two : ¬ P ⊆ {C,A} := by
    intro sub
    have := Set.ncard_le_ncard sub
    rw [Set.ncard_pair ca] at this
    omega
  obtain ⟨B,b,off⟩ := Set.not_subset.mp two
  refine ⟨A,a,B,b,ca,?_,?_⟩
  · exact fun eq ↦ off (Set.mem_insert_iff.mpr (.inl eq.symm))
  exact fun eq ↦ off (Set.mem_insert_iff.mpr (.inr eq.symm))

omit [Fintype 𝕜] in
theorem avoid (p : Bundle (free U D) P) (many : 3 ≤ P.ncard) : Disjoint (⋃₀ P) D := by
  apply Set.disjoint_left.mpr
  rintro i ⟨C,c,hi⟩ hd
  obtain ⟨A,a,_,_,ne,_⟩ := partners many C
  obtain ⟨x,hx,supp⟩ := p.pair C c A a ne
  rw [free,dual_dual] at hx
  exact (supp.symm.subset (.inl hi)).2 ((mem_center_iff.mp hx).2 i hd)

omit [Fintype 𝕜] in
theorem same (sub : Binary.dual U ≤ V) (dep : Dep U S) (hi : i ∈ S) : copies V i ⊆ S := by
  obtain ⟨x,hx,rfl⟩ := dep
  intro j hj
  exact ⟨Set.mem_univ _,(hj x (sub hx)).trans_ne hi.2⟩

omit [Fintype 𝕜] in
theorem contains (sub : Binary.dual U ≤ V) (p : Bundle U P) (many : 3 ≤ P.ncard)
    (c : C ∈ P) (hi : i ∈ C) : copies V i ⊆ C := by
  obtain ⟨A,a,B,b,ca,cb,ab⟩ := partners many C
  have left := same sub (p.pair C c A a ca) (show i ∈ C ∪ A from .inl hi)
  have right := same sub (p.pair C c B b cb) (show i ∈ C ∪ B from .inl hi)
  intro j hj
  exact (left hj).resolve_right fun ja ↦ (right hj).elim
    (Set.disjoint_left.mp (p.apart A a C c ca.symm) ja)
    (Set.disjoint_left.mp (p.apart A a B b ab) ja)

omit [Fintype 𝕜] in
theorem meets (detect : center (Binary.dual U) S = ⊥) (dep : Dep U C) (ne : C.Nonempty) :
    ∃ i ∈ C, i ∈ S := by
  obtain ⟨x,hx,rfl⟩ := dep
  by_contra! miss
  have pin : x ∈ center (Binary.dual U) S := by
    refine mem_center_iff.mpr ⟨hx,fun i his ↦ ?_⟩
    by_contra nz
    exact miss i ⟨Set.mem_univ _,nz⟩ his
  rw [detect,Submodule.mem_bot] at pin
  obtain ⟨i,_,nz⟩ := ne
  exact nz (congrFun pin i)

end Series
end
end GroupOptimization.DeltaModularIP.Shared.geelenGerardsWhittle_aux_GGW
end
