import GroupOptimization.DeltaModularIP.Shared.Grid.Pack
import GroupOptimization.DeltaModularIP.Shared.Mark.Zones
import GroupOptimization.DeltaModularIP.Shared.Relations.GroupChoice
import Mathlib.Combinatorics.Pigeonhole

/-! # Connectivity and independent linking sets on binary labels -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Grid

open Finset Matrix Module Binary Function Relations Mark Block
open scoped Classical

variable {E : Type}

def Connects (U : Space E) (S T : Set E) (k : ℕ) : Prop :=
  ∀ A : Set E, S ⊆ A → Disjoint A T → k ≤ cutOrder U A

def overlap (U : Space E) (S T : Set E) := rk U S + rk U T - rk U (S ∪ T)

def capacity (U : Space E) (S T J : Set E) := overlap (center U J) S T

def nullity (U : Space E) (X : Set E) := X.ncard - rk U X

structure LinkingSet (U : Space E) (S T J : Set E) : Prop where
  off : Disjoint (S ∪ T) J
  ind : rk U J = J.ncard
  left : rk U (S ∪ J) = rk U S + J.ncard
  right : rk U (T ∪ J) = rk U T + J.ncard

end GroupOptimization.DeltaModularIP.Shared.Grid

end

/-! # Keeping positions on the ground set through deletion and contraction -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Grid

open Finset Matrix Module Binary Function Relations Mark Block
open scoped Classical

variable {E : Type} [Fintype E]

/-- A deletion makes the removed positions free coordinates. The projection
off these labels is unchanged, and the operation is dual to pinning. -/
def free (U : Space E) (D : Set E) := dual (center (dual U) D)

end GroupOptimization.DeltaModularIP.Shared.Grid

end

/-! # Flats and points in the binary grid class -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Grid

open Finset Matrix Module Binary Function Relations Mark Block
open scoped Classical

variable {E : Type}

def hull (U : Space E) (S : Set E) := {i | rk U (insert i S) = rk U S}

def Flat (U : Space E) (F : Set E) := hull U F = F

def Points (U : Space E) (F : Set E) :=
  {P : Set E | Flat U P ∧ rk U P = 1 ∧ P ⊆ hull U F}

def pts (U : Space E) (F : Set E) := (Points U F).ncard

end GroupOptimization.DeltaModularIP.Shared.Grid

end

/-! # Spanning layers of flats in the binary grid class -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Grid

open Finset Matrix Module Binary Function Relations Mark Block
open scoped Classical

variable {E : Type}

structure Layer (U : Space E) (P Q : Set E) : Prop where
  low : Flat U P
  high : Flat U Q
  sub : P ⊆ Q
  rise : rk U Q = rk U P + 1
  span : rk U (Q \ P) = rk U Q

structure Ladder (U : Space E) (F : ℕ → Set E) (t : ℕ) : Prop where
  start : Flat U (F 0)
  step : ∀ i < t, Layer U (F i) (F (i+1))

def Good (U : Space E) (P : Set E) :=
  ∃ (F : ℕ → Set E) (t : ℕ), Ladder U F t ∧ rk U (F 0) = 1 ∧ F t = P

end GroupOptimization.DeltaModularIP.Shared.Grid

end

/-! # Small cocircuits in a flat -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Grid

open Finset Matrix Module Binary Function Relations Mark Block
open scoped Classical

variable {E : Type}

/-- A cocircuit of the restriction to a flat, specified by its complementary hyperplane. -/
structure Cocut (U : Space E) (F C : Set E) : Prop where
  sub : C ⊆ F
  flat : Flat U (F \ C)
  rank : rk U (F \ C) + 1 = rk U F

def activeOn (F : Set E) (x : Bits E) := {i ∈ F | x i ≠ 0}

def Heavy (U : Space E) (F : Set E) (k : ℕ) : Prop :=
  ∀ C, Cocut U F C → rk U F < k * rk U C

def Lightest (U : Space E) (F C D : Set E) : Prop :=
  Cocut U F C ∧ ∀ B, Cocut U F B → (D ∩ C).ncard ≤ (D ∩ B).ncard

end GroupOptimization.DeltaModularIP.Shared.Grid

end

/-! # Circuits, small cuts and one-label interfaces -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Grid

open Finset Matrix Module Binary Function Relations Mark Block
open scoped Classical

variable {E : Type}

/-- A minimal dependent set of coordinate forms. -/
structure Circuit (U : Space E) (C : Set E) : Prop where
  dep : rk U C < C.ncard
  minimal : ∀ S, S ⊂ C → rk U S = S.ncard

/-- Replacing a part by a single marked label, seen from the other part. -/
structure Compresses (U V : Space E) (A B : Set E) (f : E) : Prop where
  mark : f ∈ A
  keep : ∀ X ⊆ B, rk V X = rk U X
  read : ∀ X ⊆ B, ∀ Y ⊆ B, overlap V X (insert f Y) = overlap U X (A ∪ Y)
  off : ∀ C, Circuit V C → f ∉ C → C ⊆ B

end GroupOptimization.DeltaModularIP.Shared.Grid

end

/-! # Tight cuts in an order of the exterior -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Grid

open Finset Matrix Module Binary Function Relations Mark Block
open scoped Classical

variable {E : Type}

def Tight (U : Space E) (S T : Set E) (k : ℕ) (A : Set E) :=
  S ⊆ A ∧ Disjoint A T ∧ cutOrder U A = k

def PairedCuts (U : Space E) (S T : Set E) (k : ℕ) (e : E) :=
  ∃ A : Set E, e ∉ A ∧ Tight U S T k A ∧ Tight U S T k (insert e A)

def prefixSet (S T : Set E) (f : E → ℕ) (i : ℕ) :=
  S ∪ {e | e ∉ S ∪ T ∧ f e < i}

def OrderedCuts (U : Space E) (S T : Set E) (k : ℕ) :=
  ∃ f : E → ℕ, Set.InjOn f (S ∪ T)ᶜ ∧ ∀ i, Tight U S T k (prefixSet S T f i)

end GroupOptimization.DeltaModularIP.Shared.Grid

end

/-! # Ordered circuits with a marked last label -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Grid

open Finset Matrix Module Binary Function Relations Mark Block
open scoped Classical

variable {E : Type}

def band (C : ℕ → Set E) (a b : ℕ) : Set E := {x | ∃ i, a ≤ i ∧ i < b ∧ x ∈ C i}

structure Ordered (U : Space E) (C : ℕ → Set E) (e : E) (d : ℕ) : Prop where
  circuit : ∀ i < d, Circuit U (C i)
  apart : ∀ i < d, ∀ j < d, i ≠ j → Disjoint (C i) (C j)
  avoid : ∀ i < d, e ∉ C i
  split : ∀ j ≤ d, overlap U (band C 0 j) (insert e (band C j d)) ≤ 1

end GroupOptimization.DeltaModularIP.Shared.Grid

end

/-! # Extracting pairwise disjoint blocks across at most one common dimension -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Grid

open Finset Matrix Module Binary Function Relations Mark Block
open scoped Classical

variable {E : Type}

structure Pieces (P : Set (Set E)) : Prop where
  nonempty : ∀ C ∈ P, C.Nonempty
  apart : ∀ C ∈ P, ∀ D ∈ P, C ≠ D → Disjoint C D

/-- Each block has trivial intersection with the span of all others. -/
def Skew (U : Space E) (P : Set (Set E)) : Prop :=
  ∀ C ∈ P, overlap U C (⋃₀ (P \ {C})) = 0

/-- The blocks are circuits in the quotient by A, with mutually independent spans. -/
structure Blocks (U : Space E) (A : Set E) (P : Set (Set E)) : Prop extends Pieces P where
  outside : Disjoint A (⋃₀ P)
  circuit : ∀ C ∈ P, Circuit (center U A) C
  skew : Skew (center U A) P
  price : overlap U A (⋃₀ P) ≤ 1

end GroupOptimization.DeltaModularIP.Shared.Grid

end

/-! # Binary bundles and their relation to independent circuits -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Grid

open Finset Matrix Module Binary Function Relations Mark Block
open scoped Classical

variable {E : Type} [Fintype E]

/-- Binary dependencies on a set, extended by zero to the original labels. -/
def Dep (U : Space E) (S : Set E) : Prop :=
  ∃ x ∈ dual U, activeOn Set.univ x = S

/-- Every dependency is constant on each strand and any pair of different
strands together is a dependency. This allows all unions or just even unions. -/
structure Bundle (U : Space E) (P : Set (Set E)) : Prop extends Pieces P where
  whole : ∀ S ⊆ ⋃₀ P, Dep U S → ∀ C ∈ P, S ∩ C = ∅ ∨ C ⊆ S
  pair : ∀ C ∈ P, ∀ D ∈ P, C ≠ D → Dep U (C ∪ D)

end GroupOptimization.DeltaModularIP.Shared.Grid

end

/-! # Distinguishing grid edges by their vertex readings -/

namespace GroupOptimization.DeltaModularIP.Shared.Grid.GridBasis

variable {n : ℕ}

def start : Edge n → Vertex n :=
  Sum.elim (fun a ↦ (a.1.castSucc,a.2)) (fun a ↦ (a.1,a.2.castSucc))

def finish : Edge n → Vertex n :=
  Sum.elim (fun a ↦ (a.1.succ,a.2)) (fun a ↦ (a.1,a.2.succ))

def level (a : Vertex n) := a.1.val + a.2.val

theorem rise (e : Edge n) : level (start e) < level (finish e) := by
  cases e <;> simp [start,finish,level]

theorem different (e : Edge n) : start e ≠ finish e :=
  fun h ↦ (rise e).ne (congrArg level h)

theorem value (p : Vertex n → ZMod 2) (e : Edge n) :
    difference n p e = p (start e) + p (finish e) := by
  have eq : ∀ a b : ZMod 2, a-b = a+b := by decide
  cases e <;> exact eq _ _

private theorem endpoints {e f : Edge n} (a : start e = start f) (b : finish e = finish f) :
    e = f := by
  have ne (x : Fin n) : x.castSucc ≠ x.succ :=
    (show x.castSucc < x.succ from Nat.lt_succ_self x.val).ne
  rcases e with ⟨i,j⟩|⟨i,j⟩ <;> rcases f with ⟨k,l⟩|⟨k,l⟩ <;>
    simp [start,finish] at a b ⊢
  · exact a
  · exact (ne i (a.1.trans b.1.symm)).elim
  · exact (ne k (a.1.symm.trans b.1)).elim
  exact a

theorem distinguish {e f : Edge n}
    (same : ∀ p : Vertex n → ZMod 2, difference n p e = difference n p f) :
    e = f := by
  have test (p) := same p
  simp only [value] at test
  have swap {u v : Edge n} (ne : start u ≠ start v)
      (eq : ∀ p : Vertex n → ZMod 2, p (start u) + p (finish u) =
        p (start v) + p (finish v)) : start u = finish v := by
    by_contra miss
    have h := eq (Pi.single (start u) 1)
    simp [(different u).symm,ne.symm,Ne.symm miss] at h
  have first : start e = start f := by
    by_contra miss
    have a := rise e
    have b := rise f
    rw [swap miss test] at a
    rw [swap (Ne.symm miss) (fun p ↦ (test p).symm)] at b
    exact (lt_asymm a b)
  apply endpoints first
  by_contra miss
  have h := test (Pi.single (finish e) 1)
  rw [first] at h
  simpa [Ne.symm miss] using add_left_cancel h

end GroupOptimization.DeltaModularIP.Shared.Grid.GridBasis

/-! # Contractions and cuts of a bundle -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Grid

open Finset Matrix Module Binary Function Relations Mark Block
open scoped Classical

variable {E : Type}

/-- Empty strands are discarded after pinning. -/
def shorten (P : Set (Set E)) (J : Set E) := (fun C ↦ C \ J) '' {C ∈ P | ¬ C ⊆ J}

def straddling (P : Set (Set E)) (A : Set E) :=
  {C ∈ P | (C ∩ A).Nonempty ∧ (C \ A).Nonempty}

end GroupOptimization.DeltaModularIP.Shared.Grid

end

/-! # Two selections from a common bundle -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Grid

open Finset Matrix Module Binary Function Relations Mark Block
open scoped Classical

variable {E : Type}

/-- Independent circuit spans. -/
structure Direct (U : Space E) (P : Set (Set E)) : Prop extends Pieces P where
  circuit : ∀ C ∈ P, Circuit U C
  skew : Skew U P

def PairLinks (U : Space E) (P : Set (Set E)) (h : ℕ) : Prop :=
  ∀ C ∈ P, ∀ D ∈ P, C ≠ D →
    Connects (center U (⋃₀ (P \ {C,D}))) C D h

def CommonLinks (U : Space E) (P : Set (Set E)) (A : Set E) : Prop :=
  Disjoint (⋃₀ P) A ∧ ∀ C ∈ P, Connects U C A A.ncard

def SerialLinks (U : Space E) (P : Set (Set E)) (A : Set E) : Prop :=
  Disjoint (⋃₀ P) A ∧ ∃ f : Set E → ℕ, Set.InjOn f P ∧
    ∀ C ∈ P, Connects (center U (⋃₀ {D ∈ P | f D < f C})) C A A.ncard

def AllLinks (U : Space E) (P : Set (Set E)) (A : Set E) : Prop :=
  Disjoint (⋃₀ P) A ∧ ∀ C ∈ P, Connects (center U (⋃₀ (P \ {C}))) C A A.ncard

def WholeStrands : Prop :=
  ∀ n b : ℕ, 4 ≤ n → 1 ≤ b → ∃ t : ℕ, b ≤ t ∧
    ∀ d : ℕ, 3 ≤ d → ∃ r : ℕ, d ≤ r ∧
    ∀ {E : Type} [Fintype E] (U : Space E) (X Y : Set E) (P : Set (Set E)),
      OmitBoth n U → Disjoint X Y → Connects U X Y t →
      Bundle U P → Disjoint (X ∪ Y) (⋃₀ P) → r ≤ P.ncard →
      ∃ Q ⊆ P, Q.ncard = d ∧ Connects (center U (⋃₀ Q)) X Y b

def NoCircuitFamily : Prop :=
  ∀ n : ℕ, 4 ≤ n → ∃ m h : ℕ, 2 ≤ m ∧ 1 ≤ h ∧
    ∀ {E : Type} [Fintype E] (U : Space E) (P : Set (Set E)),
      OmitBoth n U → Direct U P → P.ncard = m → PairLinks U P h → False

end GroupOptimization.DeltaModularIP.Shared.Grid

end

/-! # Counting good flats and losses under contraction -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Grid

open Finset Matrix Module Binary Function Relations Mark Block
open scoped Classical

variable {E : Type}

def Level (U : Space E) (j : ℕ) (F : Set (Set E)) :=
  ∀ P ∈ F, Flat U P ∧ rk U P = j

def Quality (U : Space E) (j : ℕ) (F : Set (Set E)) :=
  Level U j F ∧ ∀ P ∈ F, Good U P

def above (U : Space E) (j : ℕ) (F : Set (Set E)) :=
  {Q | Flat U Q ∧ rk U Q = j+1 ∧ ∃ P ∈ F, ∃ R ∈ F, P ≠ R ∧ P ⊆ Q ∧ R ⊆ Q ∧ ¬ Q ⊆ P ∪ R}

def reduceAt (U : Space E) (F : Set (Set E)) (e : E) :=
  hull (center U {e}) '' {P ∈ F | e ∉ P}

def overFlat (U : Space E) (F : Set (Set E)) (e : E) (Q : Set E) :=
  {P ∈ F | e ∉ P ∧ hull (center U {e}) P = Q}

def totalLoss [Fintype E] (U : Space E) (F : Set (Set E)) (D : Set E) :=
  ∑ e ∈ D.toFinset, (F.ncard - (reduceAt U F e).ncard)

def flatCost (j : ℕ) := 2 ^ j * 2 ^ (2 ^ j)

end GroupOptimization.DeltaModularIP.Shared.Grid

end

/-! # Measuring long series classes by their joint rank -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Grid

open Finset Matrix Module Binary Function Relations Mark Block
open scoped Classical

variable {E : Type}

def copies (V : Space E) (e : E) := {i : E | ∀ x ∈ V, x i = x e}

def thick (V : Space E) (h : ℕ) := {e : E | h ≤ (copies V e).ncard}

/-- The long classes in the dual of every restriction have bounded joint
rank. Including copies of the zero column makes no contribution to rank. -/
def Thin [Fintype E] (U : Space E) (d h : ℕ) : Prop :=
  ∀ D, rk (center (dual U) D) (thick (center (dual U) D) h) ≤ d

def Trim (U : Space E) (d h : ℕ) : Prop :=
  ∀ A S : Set E, Disjoint A S →
    ∃ Y ⊆ S, Y.ncard ≤ h * 2 ^ nullity (center U A) S ∧
      nullity (center U A) S ≤ nullity (center U A) Y + d

end GroupOptimization.DeltaModularIP.Shared.Grid

end

/-! # Long circuits forced by large balanced cuts -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Grid

open Finset Matrix Module Binary Function Relations Mark Block
open scoped Classical

variable {E : Type}

def ConnectedPart (U : Space E) (A : Set E) : Prop :=
  cutOrder U A = 0 ∧ ∀ S ⊂ A, S.Nonempty → 0 < cutOrder U S

def Balanced (U : Space E) (W : Set E) (p k : ℕ) : Prop :=
  ∀ S : Set E, p ≤ (W ∩ S).ncard → p ≤ (W \ S).ncard → k ≤ cutOrder U S

end GroupOptimization.DeltaModularIP.Shared.Grid

end

/-! # Preparing a bundle between equally sized terminals -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Grid

open Finset Matrix Module Binary Function Relations Mark Block
open scoped Classical

variable {E : Type} [Fintype E]

/-- All positions remain in the ground type. Both the contracted and
deleted positions are given independent free coordinates. -/
def cleared (U : Space E) (J D : Set E) := free (center U J) (J ∪ D)

def ordinary (X Y : Set E) (P : Set (Set E)) := (X ∪ Y ∪ ⋃₀ P)ᶜ

def Collectible (U : Space E) (X Y : Set E) (P : Set (Set E)) (b d : ℕ) : Prop :=
  ∃ Q ⊆ P, Q.ncard = d ∧ Connects (center U (⋃₀ Q)) X Y b

structure LinkedBundle (U : Space E) (X Y : Set E) (P : Set (Set E)) (t : ℕ) : Prop where
  sep : Disjoint X Y
  left : X.ncard = t
  right : Y.ncard = t
  link : Connects U X Y t
  bundle : Bundle U P
  off : Disjoint (X ∪ Y) (⋃₀ P)

structure Prepared (U : Space E) (X Y : Set E) (P : Set (Set E)) (t : ℕ) : Prop
    extends LinkedBundle U X Y P t where
  pin : ∀ e ∈ ⋃₀ P, ¬ Connects (center U {e}) X Y t
  drop : ∀ e ∈ ordinary X Y P, Connects (free U {e}) X Y t →
    rk U {e}ᶜ < rk U Set.univ

end GroupOptimization.DeltaModularIP.Shared.Grid

end

/-! # A common basis and the order of the exterior -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Grid

open Finset Matrix Module Binary Function Relations Mark Block
open scoped Classical

variable {E : Type}

def Spans (U : Space E) (S : Set E) := rk U S = rk U Set.univ

def IsBasis (U : Space E) (S : Set E) := rk U S = S.ncard ∧ Spans U S

structure BasisOrder [Fintype E] (U : Space E) (X Y : Set E) (P : Set (Set E)) (t : ℕ)
    (f : E → ℕ) : Prop extends LinkedBundle U X Y P t where
  first : IsBasis U (X ∪ ordinary X Y P)
  last : IsBasis U (Y ∪ ordinary X Y P)
  inj : Set.InjOn f (X ∪ Y)ᶜ
  tight : ∀ i, Tight U X Y t (prefixSet X Y f i)

end GroupOptimization.DeltaModularIP.Shared.Grid

end

/-! # Row types and labels in the ordered common basis -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Grid

open Finset Matrix Module Binary Function Relations Mark Block
open scoped Classical

variable {E : Type}

def Axes (U : Space E) (B : Set E) (w : E → Bits E) : Prop :=
  ∀ r ∈ B, w r ∈ U ∧ ∀ i ∈ B, w r i = if i = r then 1 else 0

abbrev RowType (t : ℕ) := Fin (2^t)

structure RowTable [Fintype E] (U : Space E) (X Y : Set E) (P : Set (Set E)) (t : ℕ)
    (f : E → ℕ) (w : E → Bits E) (z : E → RowType t) (H : E → Set (RowType t)) : Prop
    extends BasisOrder U X Y P t f where
  axes : Axes U (X ∪ ordinary X Y P) w
  tag : ∀ r ∈ ordinary X Y P, ∀ s ∈ ordinary X Y P,
    z r = z s ↔ ∀ i ∈ Y, w r i = w s i
  bit : ∀ r ∈ ordinary X Y P, ∀ e ∈ ⋃₀ P,
    w r e = if f r < f e ∧ z r ∈ H e then 1 else 0

end GroupOptimization.DeltaModularIP.Shared.Grid

end

/-! # Intervals of strands with a common set of row types -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Grid

open Finset Matrix Module Binary Function Relations Mark Block
open scoped Classical

variable {E : Type}

def region (f : E → ℕ) (a b : ℕ) := {e | a ≤ f e ∧ f e < b}

def Slots (P : Set (Set E)) (f : E → ℕ) (g : ℕ → ℕ) (l : ℕ) :=
  StrictMono g ∧ ∀ i < l, ∃ C ∈ P, C ⊆ region f (g i) (g (i+1))

def palette {t : ℕ} (R : Set E) (f : E → ℕ) (z : E → RowType t) (a b : ℕ) :=
  z '' (R ∩ region f a b)

end GroupOptimization.DeltaModularIP.Shared.Grid

end

/-! # A selected family with a preceding gap for every strand -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Grid

open Finset Matrix Module Binary Function Relations Mark Block
open scoped Classical

variable {E : Type} {t : ℕ}

/-- W are the rows in the chosen interval. The extra strand before W
witnesses zero sums on these rows. -/
structure Window (P Q : Set (Set E)) (R W : Set E) (f : E → ℕ)
    (z : E → RowType t) (Z : Set (RowType t)) (σ : Set E → ℕ) : Prop where
  sub : Q ⊆ P
  rows : W ⊆ R
  types : z '' W = Z
  early : ∃ C ∈ P, ∀ r ∈ W, ∀ e ∈ C, f e < f r
  before : ∀ r ∈ R, r ∉ W →
    (∀ e ∈ ⋃₀ Q, f r < f e) ∨ (∀ e ∈ ⋃₀ Q, f e < f r)
  inj : Set.InjOn σ Q
  order : ∀ C ∈ Q, ∀ D ∈ Q, σ C < σ D → ∀ e ∈ C, ∀ i ∈ D, f e < f i
  gap : ∀ C ∈ Q, ∀ a ∈ Z, ∃ r ∈ W, z r = a ∧
    ∀ D ∈ Q, ∀ e ∈ D, (f r < f e ↔ σ C ≤ σ D)

end GroupOptimization.DeltaModularIP.Shared.Grid

end

/-! # Alternating intervals and gaps -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Grid

open Finset Matrix Module Binary Function Relations Mark Block
open scoped Classical

variable {E : Type} {P Q : Set (Set E)} {R W : Set E} {f g : E → ℕ}
    {t l : ℕ} {z : E → RowType t} {Z : Set (RowType t)} {σ : Set E → ℕ}

theorem Window.subset {L : Set (Set E)} (h : Window P Q R W f z Z σ) (sub : L ⊆ Q) :
    Window P L R W f z Z σ := by
  refine ⟨sub.trans h.sub,h.rows,h.types,h.early,?_,h.inj.mono sub,
    fun C c D d ↦ h.order C (sub c) D (sub d),?_⟩
  · intro r hr miss
    exact (h.before r hr miss).imp (fun le e m ↦ le e (Set.sUnion_mono sub m))
      (fun le e m ↦ le e (Set.sUnion_mono sub m))
  intro C c a ha
  obtain ⟨r,hr,eq,atRow⟩ := h.gap C (sub c) a ha
  exact ⟨r,hr,eq,fun D d ↦ atRow D (sub d)⟩

namespace Selection

variable {u : ℕ → ℕ} {C : Fin l → Set E}

def run (R : Set E) (u : ℕ → ℕ) (l : ℕ) (f : E → ℕ) :=
  R ∩ region f (u 1) (u (2*l+1))

def AtSlots (C : Fin l → Set E) (f : E → ℕ) (u : ℕ → ℕ) :=
  ∀ i : Fin l, C i ⊆ region f (u (2*i.val+2)) (u (2*i.val+3))

theorem AtSlots.ordered (h : AtSlots C f u) (mono : StrictMono u)
    {i j : Fin l} (lt : i < j) {x y : E} (hx : x ∈ C i) (hy : y ∈ C j) :
    f x < f y :=
  (h i hx).2.trans_le ((mono.monotone (by omega : 2*i.val+3 ≤ 2*j.val+2)).trans (h j hy).1)

theorem AtSlots.inj (h : AtSlots C f u) (mono : StrictMono u) (ne : ∀ i, (C i).Nonempty) :
    Injective C := by
  intro i j eq
  obtain ⟨x,hx⟩ := ne i
  have hy : x ∈ C j := eq ▸ hx
  rcases lt_trichotomy i j with l|e|r
  · exact (lt_irrefl _ (h.ordered mono l hx hy)).elim
  · exact e
  exact (lt_irrefl _ (h.ordered mono r hy hx)).elim

theorem AtSlots.bound (h : AtSlots C f u) (mono : StrictMono u)
    {x : E} (hx : x ∈ ⋃₀ Set.range C) : x ∈ region f (u 1) (u (2*l+1)) := by
  obtain ⟨_,⟨i,rfl⟩,hi⟩ := hx
  exact ⟨(mono.monotone (by omega : 1 ≤ 2*i.val+2)).trans (h i hi).1,
    (h i hi).2.trans_le (mono.monotone (by omega))⟩

theorem AtSlots.gap (h : AtSlots C f u) (mono : StrictMono u)
    (colors : ∀ i < 2*l+1, palette R f z (u i) (u (i+1)) = Z)
    (i : Fin l) {a : RowType t} (ha : a ∈ Z) :
    ∃ r ∈ run R u l f, z r = a ∧ ∀ j : Fin l, ∀ x ∈ C j, (f r < f x ↔ i ≤ j) := by
  rw [← colors (2*i.val+1) (by omega)] at ha
  obtain ⟨r,⟨rR,lo,hi⟩,code⟩ := ha
  have mem : r ∈ run R u l f := ⟨rR,(mono.monotone (by omega : 1 ≤ 2*i.val+1)).trans lo,
    hi.trans_le (mono.monotone (by omega))⟩
  refine ⟨r,mem,code,fun j x hx ↦ ⟨fun lt ↦ ?_,fun le ↦ ?_⟩⟩
  · by_contra! wrong
    have a := (h j hx).2
    have b : u (2*j.val+3) ≤ u (2*i.val+1) := mono.monotone (by omega)
    exact lt_irrefl _ (lt.trans (a.trans_le (b.trans lo)))
  · exact hi.trans_le ((mono.monotone (by omega : 2*i.val+1+1 ≤ 2*j.val+2)).trans (h j hx).1)

end Selection

end GroupOptimization.DeltaModularIP.Shared.Grid

end

/-! # One strand before an interval and a gap for each selected strand -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Grid.Selection

open Finset Matrix Module Binary Function Relations Mark Block
open scoped Classical

variable {E : Type} {P : Set (Set E)} {R : Set E} {u : ℕ → ℕ}
    {t l : ℕ} {z : E → RowType t} {Z : Set (RowType t)}

theorem run_palette (f : E → ℕ) (mono : StrictMono u) (hl : 1 ≤ l)
    (colors : ∀ i < 2*l+1, palette R f z (u i) (u (i+1)) = Z) :
    z '' run R u l f = Z := by
  apply Set.Subset.antisymm
  · rintro a ⟨r,⟨rr,lo,hi⟩,rfl⟩
    have first : u 0 ≤ f r := (mono.monotone (by decide : 0 ≤ 1)).trans lo
    have someCut : ∃ i, f r < u i := ⟨_,hi⟩
    let j := Nat.find someCut
    have up : f r < u j := Nat.find_spec someCut
    have last : j ≤ 2*l+1 := Nat.find_min' someCut hi
    have pos : j ≠ 0 := fun eq ↦ first.not_gt (eq ▸ up)
    have low : u (j-1) ≤ f r := le_of_not_gt (Nat.find_min someCut (show j-1 < j by omega))
    rw [← colors (j-1) (by omega)]
    exact ⟨r,⟨rr,low,by rwa [Nat.sub_add_cancel (by omega : 1 ≤ j)]⟩,rfl⟩
  intro a mem
  rw [← colors 1 (by omega)] at mem
  obtain ⟨r,⟨rr,lo,hi⟩,eq⟩ := mem
  exact ⟨r,⟨rr,lo,hi.trans_le (mono.monotone (by omega))⟩,eq⟩

theorem build_window (f : E → ℕ) (hl : 1 ≤ l) (parts : Pieces P)
    (slots : Slots P f u (2*l+1))
    (colors : ∀ i < 2*l+1, palette R f z (u i) (u (i+1)) = Z) :
    ∃ Q W σ, Q.ncard = l ∧ Window P Q R W f z Z σ := by
  have mono := slots.1
  choose C part take using fun i : Fin l ↦ slots.2 (2*i.val+2) (by omega)
  have ok : AtSlots C f u := take
  have inj := ok.inj mono (fun i ↦ parts.nonempty _ (part i))
  let _ : Nonempty (Fin l) := ⟨⟨0,hl⟩⟩
  let σ := fun D ↦ (invFun C D).val
  have val (i : Fin l) : σ (C i) = i.val := congrArg Fin.val (leftInverse_invFun inj i)
  refine ⟨Set.range C,run R u l f,σ,by rw [Set.ncard_range_of_injective inj]; simp,
    Set.range_subset_iff.mpr part,Set.inter_subset_left,run_palette f mono hl colors,?_,?_,?_,?_,?_⟩
  · obtain ⟨D,d,prior⟩ := slots.2 0 (by omega)
    exact ⟨D,d,fun _ hr _ he ↦ (prior he).2.trans_le hr.2.1⟩
  · intro r rr out
    by_cases h : f r < u 1
    · exact Or.inl fun _ he ↦ h.trans_le (ok.bound mono he).1
    have late : u (2*l+1) ≤ f r := le_of_not_gt fun small ↦
      out ⟨rr,le_of_not_gt h,small⟩
    exact Or.inr fun _ he ↦ (ok.bound mono he).2.trans_le late
  · rintro _ ⟨i,rfl⟩ _ ⟨j,rfl⟩ eq
    rw [val,val] at eq
    exact congrArg C (Fin.ext eq)
  · rintro _ ⟨i,rfl⟩ _ ⟨j,rfl⟩ lt _ he _ hj
    rw [val,val] at lt
    exact ok.ordered mono (show i < j from lt) he hj
  rintro _ ⟨i,rfl⟩ a ha
  obtain ⟨r,rw',eq,good⟩ := ok.gap mono colors i ha
  refine ⟨r,rw',eq,?_⟩
  rintro _ ⟨j,rfl⟩ x hx
  rw [val,val]
  exact good j x hx

end GroupOptimization.DeltaModularIP.Shared.Grid.Selection

end

/-! # Preserving a linking set while contracting terminal labels -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Grid

open Finset Matrix Module Binary Function Relations Mark Block
open scoped Classical

variable {E : Type}

def Keep (U : Space E) (S T J : Set E) (k : ℕ) :=
  ∃ X ⊆ S, ∃ Y ⊆ T, X.ncard = k ∧ Y.ncard = k ∧
    let W := center U ((S \ X) ∪ (T \ Y))
    LinkingSet W X Y J ∧ capacity W X Y J = k ∧ Connects W X Y k

end GroupOptimization.DeltaModularIP.Shared.Grid

end

/-! # Detecting partial sums on the chosen rows -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Grid

open Finset Matrix Module Binary Function Relations Mark Block
open scoped Classical

variable {E : Type} [Fintype E]

def response (x : Bits E) (S : Set E) : ZMod 2 := ∑ e ∈ S.toFinset, x e

def silent (w : E → Bits E) (W S : Set E) : Prop :=
  ∀ r ∈ W, response (w r) S = 0

def MinimalSum (w : E → Bits E) (W C : Set E) : Prop :=
  silent w W C ∧ ∀ S ⊂ C, S.Nonempty → ¬ silent w W S

def FullSums (w : E → Bits E) (W : Set E) (Q : Set (Set E)) : Prop :=
  ∀ S ⊆ ⋃₀ Q, silent w W S → ∀ C ∈ Q, S ∩ C = ∅ ∨ C ⊆ S

def sumBudget (t : ℕ) := 2^(t + 2^t)

end GroupOptimization.DeltaModularIP.Shared.Grid

end

/-! # Repeated incidence patterns on a set of row types -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Grid

open Finset Matrix Module Binary Function Relations Mark Block
open scoped Classical

variable {E : Type} {t : ℕ}

def pattern (H : E → Set (RowType t)) (Z : Set (RowType t)) (C : Set E) :=
  (fun e ↦ H e ∩ Z) '' C

def ConnectedEdges {T : Type} (F : Set (Set T)) : Prop :=
  ∀ A ⊂ ⋃₀ F, A.Nonempty → ∃ D ∈ F, (D ∩ A).Nonempty ∧ (D \ A).Nonempty

structure Repeated [Fintype E] (U : Space E) (X Y : Set E) (P Q : Set (Set E)) (t : ℕ)
    (f : E → ℕ) (w : E → Bits E) (z : E → RowType t) (H : E → Set (RowType t))
    (W : Set E) (Z : Set (RowType t)) (σ : Set E → ℕ) (F : Set (Set (RowType t))) : Prop where
  table : RowTable U X Y P t f w z H
  win : Window P Q (ordinary X Y P) W f z Z σ
  one : ∀ C ∈ Q, MinimalSum w W C
  same : ∀ C ∈ Q, pattern H Z C = F
  sums : FullSums w W Q
  connected : ConnectedEdges F

end GroupOptimization.DeltaModularIP.Shared.Grid

end

/-! # Partial sums and their records outside a window

A partial strand silent inside the window only needs a record of its
responses on the first terminals and one parity for each row type.
-/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Grid.Bad

open Relations
open scoped Classical

variable {E : Type} [Fintype E] {U : Space E} {X Y W C S T : Set E}
    {P Q : Set (Set E)} {t : ℕ} {f : E → ℕ} {w : E → Bits E}
    {z : E → RowType t} {H : E → Set (RowType t)}
    {Z : Set (RowType t)} {σ : Set E → ℕ}

theorem union (x : Bits E) (dis : Disjoint S T) :
    response x (S ∪ T) = response x S + response x T := by
  unfold response
  rw [← Finset.sum_union (Set.disjoint_toFinset.mpr dis)]
  apply Finset.sum_congr _ (fun _ _ ↦ rfl)
  ext
  simp

theorem equal_on (x y : Bits E) (S : Set E) (eq : ∀ i ∈ S, x i = y i) :
    response x S = response y S :=
  Finset.sum_congr rfl (fun i hi ↦ eq i (Set.mem_toFinset.mp hi))

theorem after (tab : RowTable U X Y P t f w z H) {r : E} (hr : r ∈ ordinary X Y P)
    (sub : S ⊆ ⋃₀ P) (late : ∀ e ∈ S, f e < f r) : response (w r) S = 0 := by
  apply Finset.sum_eq_zero
  intro e he
  have mem := Set.mem_toFinset.mp he
  rw [tab.bit r hr e (sub mem),ite_eq_right]
  exact fun h ↦ (late e mem).not_gt h.1

theorem strand (laws : (
    open Finset Matrix Module Binary Function Mark Block in
    ∀ {E : Type} [Fintype E] (U : Space E) (B : Set E) (w : E → Bits E) (S : Set E),
      (Dep U S ↔ ∀ x ∈ U, response x S = 0) ∧
      (IsBasis U B → Axes U B w → (Dep U S ↔ silent w B S)))) (tab : RowTable U X Y P t f w z H)
    (win : Window P Q (ordinary X Y P) W f z Z σ) (c : C ∈ P) : silent w W C := by
  obtain ⟨D,d,early⟩ := win.early
  intro r hr
  have before := after tab (win.rows hr) (Set.subset_sUnion_of_mem d) (early r hr)
  by_cases eq : C = D
  · exact eq.symm ▸ before
  have both := ((laws U _ _ _).2 tab.first tab.axes).mp
    (tab.bundle.pair C c D d eq) r (.inr (win.rows hr))
  rwa [union _ (tab.bundle.apart C c D d eq),before,add_zero] at both

def column (H : E → Set (RowType t)) (a : RowType t) : Bits E :=
  fun e ↦ if a ∈ H e then 1 else 0

def code (X : Set E) (w : E → Bits E) (H : E → Set (RowType t)) (S : Set E) :
    (X → ZMod 2) × (RowType t → ZMod 2) :=
  (fun r ↦ response (w r) S, fun a ↦ response (column H a) S)

theorem same (laws : (
    open Finset Matrix Module Binary Function Mark Block in
    ∀ {E : Type} [Fintype E] (U : Space E) (B : Set E) (w : E → Bits E) (S : Set E),
      (Dep U S ↔ ∀ x ∈ U, response x S = 0) ∧
      (IsBasis U B → Axes U B w → (Dep U S ↔ silent w B S)))) (tab : RowTable U X Y P t f w z H)
    (win : Window P Q (ordinary X Y P) W f z Z σ) (sub : S ⊆ ⋃₀ Q) (inc : T ⊆ ⋃₀ Q)
    (left : silent w W S) (right : silent w W T) (dis : Disjoint S T)
    (eq : code X w H S = code X w H T) : Dep U (S ∪ T) := by
  apply ((laws U _ _ _).2 tab.first tab.axes).mpr
  intro r hr
  rw [union _ dis]
  suffices response (w r) S = response (w r) T by
    rw [this]
    exact (by decide : ∀ b : ZMod 2, b+b = 0) _
  rcases hr with hx | ho
  · exact congrFun (congrArg Prod.fst eq) ⟨r,hx⟩
  by_cases inside : r ∈ W
  · rw [left r inside,right r inside]
  have qp := Set.sUnion_mono win.sub
  rcases win.before r ho inside with first | last
  · have agrees (e : E) (he : e ∈ ⋃₀ Q) : w r e = column H (z r) e := by
      simp only [tab.bit r ho e (qp he),column, first e he, true_and]
    rw [equal_on _ _ S (fun i hi ↦ agrees i (sub hi)),
        equal_on _ _ T (fun i hi ↦ agrees i (inc hi))]
    exact congrFun (congrArg Prod.snd eq) (z r)
  rw [after tab ho (sub.trans qp) (fun e he ↦ last e (sub he)),
    after tab ho (inc.trans qp) (fun e he ↦ last e (inc he))]

end GroupOptimization.DeltaModularIP.Shared.Grid.Bad

end

/-! # Bounding the number of strands with a silent proper subset

Two such subsets from distinct strands cannot have the same record.
Otherwise their union would be a dependency cutting a strand in two.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Grid

open Relations
open scoped Classical

theorem badLimit_of_laws (laws : (
    open Finset Matrix Module Binary Function Mark Block in
    ∀ {E : Type} [Fintype E] (U : Space E) (B : Set E) (w : E → Bits E) (S : Set E),
      (Dep U S ↔ ∀ x ∈ U, response x S = 0) ∧
      (IsBasis U B → Axes U B w → (Dep U S ↔ silent w B S)))) :
    open Finset Matrix Module Binary Function Mark Block in
    ∀ {E : Type} [Fintype E] (U : Space E) (X Y : Set E) (P Q : Set (Set E)) (t : ℕ)
      (f : E → ℕ) (w : E → Bits E) (z : E → RowType t) (H : E → Set (RowType t))
      (W : Set E) (Z : Set (RowType t)) (σ : Set E → ℕ),
      RowTable U X Y P t f w z H → Window P Q (ordinary X Y P) W f z Z σ →
      {C ∈ Q | ¬ MinimalSum w W C}.ncard ≤ sumBudget t := by
  intro E _ U X Y P Q t f w z H W Z σ tab win
  let bad := {C ∈ Q | ¬ MinimalSum w W C}
  have witness (C : bad) : ∃ S ⊂ C.val, S.Nonempty ∧ silent w W S := by
    by_contra none
    exact C.property.2 ⟨Bad.strand laws tab win (win.sub C.property.1),
      fun S ss ne silentS ↦ none ⟨S,ss,ne,silentS⟩⟩
  choose S strict ne quiet using witness
  have inside (C : bad) : S C ⊆ ⋃₀ Q :=
    (strict C).1.trans (Set.subset_sUnion_of_mem C.property.1)
  have inj : Function.Injective (fun C ↦ Bad.code X w H (S C)) := by
    intro C D same
    apply Subtype.ext
    by_contra diff
    have c := win.sub C.property.1
    have d := win.sub D.property.1
    have dis := tab.bundle.apart C c D d diff
    have dep := Bad.same laws tab win (inside C) (inside D) (quiet C) (quiet D)
      (dis.mono (strict C).1 (strict D).1) same
    have sub := (Set.union_subset (inside C) (inside D)).trans (Set.sUnion_mono win.sub)
    rcases tab.bundle.whole _ sub dep C c with empty | full
    · obtain ⟨i,hi⟩ := ne C
      exact empty.subset ⟨.inl hi,(strict C).1 hi⟩
    exact (strict C).2 fun i hi ↦ (full hi).resolve_right
      (fun hit ↦ Set.disjoint_left.mp dis hi ((strict D).1 hit))
  have bound := Fintype.card_le_of_injective _ inj
  change bad.ncard ≤ sumBudget t
  rw [← Nat.card_coe_set_eq,Nat.card_eq_fintype_card]
  refine bound.trans_eq ?_
  rw [Fintype.card_prod,Fintype.card_fun,Fintype.card_fun, ZMod.card,
    ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq, tab.left, sumBudget, pow_add]
  simp [RowType]

end GroupOptimization.DeltaModularIP.Shared.Grid

/-! # Density tests by entries on a labelled basis -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Grid

open Finset Matrix Module Binary Function Relations Mark Block
open scoped Classical

variable {E : Type}

/-- No zero or repeated columns in the given table. -/
def Distinct (w : E → Bits E) (B D : Set E) : Prop :=
  (∀ e ∈ D, ∃ r ∈ B, w r e ≠ 0) ∧
    ∀ e ∈ D, ∀ i ∈ D, (∀ r ∈ B, w r e = w r i) → e = i

def Sparse (n a : ℕ) : Prop :=
  ∀ {E : Type} [Fintype E] (U : Space E), OmitBoth n U → ∀ S, pts U S ≤ a * rk U S

end GroupOptimization.DeltaModularIP.Shared.Grid

end

/-! # Reading the last strand of a silent sum -/

namespace GroupOptimization.DeltaModularIP.Shared.Grid

open Relations Finset
open scoped Classical

namespace Last

variable {E : Type} [Fintype E] {U : Space E} {X Y W S C : Set E} {P Q : Set (Set E)}
    {t : ℕ} {f : E → ℕ} {w : E → Bits E} {z : E → RowType t} {H : E → Set (RowType t)}
    {Z : Set (RowType t)} {σ : Set E → ℕ}

theorem split_sum (x : Bits E) (T R : Set E) (eq : S = T ∪ R) (off : Disjoint T R) :
    response x S = response x T + response x R := by
  have un : S.toFinset = T.toFinset ∪ R.toFinset := by ext; simp [eq]
  have dis : Disjoint T.toFinset R.toFinset := Finset.disjoint_left.mpr
    fun _ ht hr ↦ Set.disjoint_left.mp off (Set.mem_toFinset.mp ht) (Set.mem_toFinset.mp hr)
  unfold response
  rw [un,sum_union dis]

theorem decompose (x : Bits E) (S C : Set E) :
    response x S = response x (S ∩ C) + response x (S \ C) :=
  split_sum x _ _ (Set.inter_union_sdiff S C).symm
    (Set.disjoint_left.mpr fun _ hi hj ↦ hj.2 hi.2)

theorem equal (x y : Bits E) (T : Set E) (same : ∀ i ∈ T, x i = y i) :
    response x T = response y T :=
  sum_congr rfl (fun i hi ↦ same i (Set.mem_toFinset.mp hi))

theorem vanish (x : Bits E) (T : Set E) (zero : ∀ i ∈ T, x i = 0) :
    response x T = 0 :=
  sum_eq_zero (fun i hi ↦ zero i (Set.mem_toFinset.mp hi))

theorem restrict (x : Bits E) (zero : ∀ e ∈ S \ C, x e = 0) :
    response x (S ∩ C) = response x S := by
  rw [decompose x S C,vanish x _ zero,add_zero]

theorem remove (a : silent w W S) (b : silent w W (S ∩ C)) : silent w W (S \ C) := by
  intro r hr
  have x := a r hr
  rwa [decompose _ S C,b r hr,zero_add] at x

/-- A row that still sees any earlier strand reads the last strand exactly
as does a row of the same type in the gap preceding that strand. -/
theorem final_sum (tab : RowTable U X Y P t f w z H)
    (win : Window P Q (ordinary X Y P) W f z Z σ) (c : C ∈ Q)
    (last : ∀ D ∈ Q, σ D ≤ σ C) (sub : S ⊆ ⋃₀ Q) (zero : silent w W S) :
    silent w W (S ∩ C) := by
  have prev (e : E) (he : e ∈ S \ C) : ∃ D ∈ Q, e ∈ D ∧ σ D < σ C := by
    obtain ⟨D,d,ed⟩ := sub he.1
    exact ⟨D,d,ed,lt_of_le_of_ne (last D d) fun eq ↦ he.2 ((win.inj d c eq) ▸ ed)⟩
  have inside := sub.trans (Set.sUnion_mono win.sub)
  intro r hr
  by_cases late : ∃ e ∈ S \ C, f r < f e
  · obtain ⟨e,he,after⟩ := late
    obtain ⟨D,d,ed,lt⟩ := prev e he
    have typ : z r ∈ Z := win.types.subset ⟨r,hr,rfl⟩
    obtain ⟨s,hs,same,atGap⟩ := win.gap C c _ typ
    have agree : response (w r) (S ∩ C) = response (w s) (S ∩ C) := by
      apply equal
      rintro i ⟨is',ic⟩
      have ri := after.trans (win.order D d C c lt e ed i ic)
      have si := (atGap C c i ic).mpr le_rfl
      rw [tab.bit r (win.rows hr) i (inside is'),tab.bit s (win.rows hs) i (inside is'),same]
      simp [ri,si]
    refine agree.trans ((restrict _ ?_).trans (zero s hs))
    intro i hi
    obtain ⟨B,b,ib,lt'⟩ := prev i hi
    rw [tab.bit s (win.rows hs) i (inside hi.1)]
    simp [(atGap B b i ib),lt'.not_ge]
  refine (restrict _ ?_).trans (zero r hr)
  intro i hi
  have miss : ¬ f r < f i := fun lt ↦ late ⟨i,hi,lt⟩
  rw [tab.bit r (win.rows hr) i (inside hi.1)]
  simp [miss]

theorem all (tab : RowTable U X Y P t f w z H)
    (win : Window P Q (ordinary X Y P) W f z Z σ)
    (minimal : ∀ C ∈ Q, MinimalSum w W C) (n : ℕ) (size : Q.ncard ≤ n) :
    FullSums w W Q := by
  induction n generalizing Q with
  | zero =>
    intro S _ _ D d
    have pos := (Set.ncard_pos Q.toFinite).mpr ⟨D,d⟩
    omega
  | succ n ih =>
    intro S sub zero D d
    obtain ⟨C,c,last⟩ := Set.exists_max_image Q σ Q.toFinite ⟨D,d⟩
    have final := final_sum tab win c last sub zero
    by_cases eq : D = C
    · subst D
      rcases (S ∩ C).eq_empty_or_nonempty with empty|ne
      · exact .inl empty
      right
      by_contra miss
      have proper : S ∩ C ⊂ C :=
        ⟨Set.inter_subset_right,fun le ↦ miss (le.trans Set.inter_subset_left)⟩
      exact (minimal C c).2 _ proper ne final
    have smaller : (Q \ {C}).ncard ≤ n := by
      rw [Set.ncard_sdiff_singleton_of_mem c]
      omega
    have rest := ih (win.subset Set.sdiff_subset) (fun T h ↦ minimal T h.1) smaller
    have incl : S \ C ⊆ ⋃₀ (Q \ {C}) := by
      rintro i ⟨hi,miss⟩
      obtain ⟨T,h,it⟩ := sub hi
      exact ⟨T,⟨h,fun same ↦ miss ((show T = C from same) ▸ it)⟩,it⟩
    rcases rest _ incl (remove zero final) D ⟨d,eq⟩ with empty|full
    · have dis := tab.bundle.apart D (win.sub d) C (win.sub c) eq
      left
      apply Set.eq_empty_of_subset_empty
      rintro i ⟨hi,id⟩
      exact empty.subset ⟨⟨hi,Set.disjoint_left.mp dis id⟩,id⟩
    exact .inr (full.trans Set.sdiff_subset)

end Last

theorem lastStrand :
    open Matrix Module Binary Function Mark Block in
    ∀ {E : Type} [Fintype E] (U : Space E) (X Y : Set E) (P Q : Set (Set E)) (t : ℕ)
      (f : E → ℕ) (w : E → Bits E) (z : E → RowType t) (H : E → Set (RowType t))
      (W : Set E) (Z : Set (RowType t)) (σ : Set E → ℕ),
      RowTable U X Y P t f w z H → Window P Q (ordinary X Y P) W f z Z σ →
      (∀ C ∈ Q, MinimalSum w W C) → FullSums w W Q := by
  intro E _ U X Y P Q t f w z H W Z σ tab win minimal
  exact Last.all tab win minimal _ le_rfl

end GroupOptimization.DeltaModularIP.Shared.Grid

/-! # Repeating hyperedges along independent columns -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Grid

open Finset Matrix Module Binary Function Relations Mark Block
open scoped Classical

variable {T E : Type} {l : ℕ}

def levelSet (F : Set (Set T)) (l : ℕ) := (⋃₀ F) ×ˢ (Set.univ : Set (Fin l))

/-- A basis indexed by the used row types and the successive gaps.
Each hyperedge has a reading on the prefix at each level. -/
structure Levels (U : Space E) (Y : Set E) (F : Set (Set T)) (r : T × Fin l → E)
    (c : Set T → Fin l → E) (w : E → Bits E) : Prop where
  inj : Set.InjOn r (levelSet F l)
  basis : IsBasis U (r '' levelSet F l)
  axes : Axes U (r '' levelSet F l) w
  off : Disjoint (r '' levelSet F l) Y
  tag : ∀ a ∈ ⋃₀ F, ∀ b ∈ ⋃₀ F, ∀ i j,
    (∀ e ∈ Y, w (r (a,i)) e = w (r (b,j)) e) → a = b
  ext : ∀ D ∈ F, ∀ j, c D j ∉ r '' levelSet F l
  bit : ∀ a ∈ ⋃₀ F, ∀ i, ∀ D ∈ F, ∀ j,
    w (r (a,i)) (c D j) = if i ≤ j ∧ a ∈ D then 1 else 0

def adjacentTypes {T : Type} (F : Set (Set T)) (v : T) :=
  {u : T | u ≠ v ∧ ∃ D ∈ F, v ∈ D ∧ u ∈ D}

end GroupOptimization.DeltaModularIP.Shared.Grid

end

/-! # Selecting a circuit family by two passes -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Grid

open Finset Matrix Module Binary Function Relations Mark Block
open scoped Classical

def FirstPass : Prop :=
  ∀ n b l : ℕ, 4 ≤ n → 1 ≤ b →
    ∃ t r : ℕ, b ≤ t ∧ 3 ≤ r ∧
    ∀ {E : Type} [Fintype E] (U : Space E) (A : Set E) (P : Set (Set E)),
      OmitBoth n U → A.ncard = t → Bundle U P → r ≤ P.ncard → CommonLinks U P A →
      ∃ R ∈ P, ∃ Q ⊆ P \ {R}, ∃ B ⊆ A, Q.ncard = l ∧ B.ncard = b ∧
        Direct (center U R) Q ∧ SerialLinks (center U R) Q B

def SecondPass : Prop :=
  ∀ n b l : ℕ, 4 ≤ n → 1 ≤ b →
    ∃ t r : ℕ, b ≤ t ∧ 3 ≤ r ∧
    ∀ {E : Type} [Fintype E] (U : Space E) (A : Set E) (P : Set (Set E)),
      OmitBoth n U → A.ncard = t → Direct U P → r ≤ P.ncard → SerialLinks U P A →
      ∃ Q ⊆ P, ∃ B ⊆ A, Q.ncard = l ∧ B.ncard = b ∧ Direct U Q ∧ AllLinks U Q B

end GroupOptimization.DeltaModularIP.Shared.Grid

end

/-! # Bounding the size of an edge

On the rows above an edge, the last terminals distinguish different
types, and the edge's own columns distinguish different levels.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Grid

open Relations
open scoped Classical

namespace Incidence

theorem range_bound {I E : Type} [Fintype I] (f : I → E) :
    (Set.range f).ncard ≤ Nat.card I := by
  rw [← Nat.card_coe_set_eq]
  exact Nat.card_le_card_of_surjective (Set.rangeFactorization f) Set.rangeFactorization_surjective

variable {E T : Type} {U : Space E} {Y : Set E} {F : Set (Set T)} {l : ℕ}
    {r : T × Fin l → E} {c : Set T → Fin l → E} {w : E → Bits E}

theorem read_iff (tab : Levels U Y F r c w) {D : Set T} (d : D ∈ F) {a : T} (ha : a ∈ D)
    (i j : Fin l) : w (r (a,i)) (c D j) = 1 ↔ i ≤ j := by
  rw [tab.bit a (Set.subset_sUnion_of_mem d ha) i D d j]
  simp [ha]

theorem rows (tab : Levels U Y F r c w) {D : Set T} (d : D ∈ F) :
    Distinct (fun i x ↦ w x i) (Y ∪ Set.range (c D))
      (r '' (D ×ˢ (Set.univ : Set (Fin l)))) := by
  constructor
  · rintro _ ⟨⟨a,i⟩,⟨ha,_⟩,rfl⟩
    exact ⟨c D i,.inr (Set.mem_range_self i),((read_iff tab d ha i i).mpr le_rfl).trans_ne
      one_ne_zero⟩
  rintro _ ⟨⟨a,i⟩,⟨ha,_⟩,rfl⟩ _ ⟨⟨b,j⟩,⟨hb,_⟩,rfl⟩ eq
  have same := tab.tag a (Set.subset_sUnion_of_mem d ha) b (Set.subset_sUnion_of_mem d hb)
    i j (fun e he ↦ eq e (.inl he))
  have time : i = j := le_antisymm
    ((read_iff tab d ha i j).mp ((eq _ (.inr (Set.mem_range_self j))).trans
      ((read_iff tab d hb j j).mpr le_rfl)))
    ((read_iff tab d hb j i).mp ((eq _ (.inr (Set.mem_range_self i))).symm.trans
      ((read_iff tab d ha i i).mpr le_rfl)))
  rw [same,time]

end Incidence

theorem edgeSize_of_rows (rows : (
    open Finset Matrix Module Binary Function Mark Block in
    ∀ (n a : ℕ), Sparse n a → ∀ {E : Type} [Fintype E] (U : Space E)
      (B D L : Set E) (w : E → Bits E),
      OmitBoth n U → IsBasis U B → Axes U B w → D ⊆ B → Disjoint B L →
      Distinct (fun i r ↦ w r i) L D → D.ncard ≤ a * L.ncard)) :
    open Finset Matrix Module Binary Function Mark Block in
    ∀ n a : ℕ, Sparse n a →
    ∀ {E T : Type} [Fintype E] [Fintype T] {l : ℕ} (U : Space E)
      (Y : Set E) (F : Set (Set T)) (r : T × Fin l → E) (c : Set T → Fin l → E)
      (w : E → Bits E), OmitBoth n U → Levels U Y F r c w → Y.ncard ≤ l → 1 ≤ l →
      ∀ D ∈ F, D.ncard ≤ 2*a := by
  intro n a sparse E T _ _ l U Y F r c w exc tab small pos D d
  have sub : D ×ˢ (Set.univ : Set (Fin l)) ⊆ levelSet F l :=
    fun _ h ↦ ⟨Set.subset_sUnion_of_mem d h.1,h.2⟩
  have off : Disjoint (r '' levelSet F l) (Y ∪ Set.range (c D)) := by
    refine Set.disjoint_union_right.mpr ⟨tab.off,Set.disjoint_left.mpr ?_⟩
    rintro _ mem ⟨j,rfl⟩
    exact tab.ext D d j mem
  have bound := rows n a sparse U _ _ _ w exc tab.basis tab.axes (Set.image_mono sub) off
    (Incidence.rows tab d)
  rw [(tab.inj.mono sub).ncard_image,Set.ncard_prod,Set.ncard_univ,Nat.card_fin] at bound
  have sz := Incidence.range_bound (c D)
  rw [Nat.card_fin] at sz
  apply Nat.le_of_mul_le_mul_right _ pos
  calc
    _ ≤ _ := bound
    _ ≤ a * (l+l) := Nat.mul_le_mul_left _ ((Set.ncard_union_le _ _).trans (Nat.add_le_add small sz))
    _ = 2*a*l := by ring

end GroupOptimization.DeltaModularIP.Shared.Grid

/-! # Distinguishing incident edges

A minimum cover of all neighbors consists of incident edges with
private witnesses. This suffices locally for the degree bound, without
restricting the collection of edges at any other vertex.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Grid.Incidence

open scoped Classical

variable {T : Type} [Fintype T] {F : Set (Set T)} {k : ℕ}

private theorem cover_size (P : Set (Set T)) (small : ∀ D ∈ P, D.ncard ≤ k) :
    (⋃₀ P).ncard ≤ k * P.ncard := by
  induction P, P.toFinite using Set.Finite.induction_on with
  | empty => simp
  | @insert D P fresh _ ih =>
    rw [Set.sUnion_insert,Set.ncard_insert_of_notMem fresh,Nat.mul_succ,Nat.add_comm _ k]
    exact (Set.ncard_union_le _ _).trans (Nat.add_le_add (small D (Set.mem_insert _ _))
      (ih (fun C c ↦ small C (Set.mem_insert_of_mem _ c))))

theorem incident (v : T) (small : ∀ D ∈ F, D.ncard ≤ k)
    (many : k^2 < (adjacentTypes F v).ncard) :
    ∃ (D : Fin (k+1) → Set T) (u : Fin (k+1) → T),
      (∀ i, D i ∈ F) ∧ (∀ i, v ∈ D i) ∧ (∀ i, u i ∈ D i) ∧
        ∀ i j, u i ∈ D j → i = j := by
  let candidates := {P : Set (Set T) | P ⊆ {D ∈ F | v ∈ D} ∧ adjacentTypes F v ⊆ ⋃₀ P}
  have existsCover : candidates.Nonempty := by
    refine ⟨{D ∈ F | v ∈ D},Set.Subset.rfl,?_⟩
    rintro x ⟨_,D,d,hv,hx⟩
    exact ⟨D,⟨d,hv⟩,hx⟩
  obtain ⟨P,⟨sub,cov⟩,least⟩ := Set.exists_min_image candidates Set.ncard
    candidates.toFinite existsCover
  have enough : k+1 ≤ P.ncard := by
    by_contra! few
    have bd := cover_size P (k := k) (fun D d ↦ small D (sub d).1)
    rw [pow_two] at many
    exact many.not_ge ((Set.ncard_le_ncard cov).trans (bd.trans
      (Nat.mul_le_mul_left _ (Nat.le_of_lt_succ few))))
  have witness (D : Set T) (d : D ∈ P) : ∃ u ∈ D, ∀ B ∈ P, u ∈ B → D = B := by
    have miss : ¬ adjacentTypes F v ⊆ ⋃₀ (P \ {D}) := by
      intro cover
      have bound := least (P \ {D}) ⟨Set.sdiff_subset.trans sub,cover⟩
      rw [Set.ncard_sdiff_singleton_of_mem d] at bound
      omega
    obtain ⟨u,hu,out⟩ := Set.not_subset.mp miss
    have unique (B : Set T) (b : B ∈ P) (ub : u ∈ B) : D = B := by
      by_contra ne
      exact out ⟨B,⟨b,Ne.symm ne⟩,ub⟩
    obtain ⟨B,b,ub⟩ := cov hu
    exact ⟨u,by rw [unique B b ub]; exact ub,unique⟩
  obtain ⟨Q,inc,size⟩ := Set.exists_subset_card_eq enough
  let g := (Fintype.equivFinOfCardEq
    (show Fintype.card Q = k+1 by rw [← Nat.card_eq_fintype_card,Nat.card_coe_set_eq,size])).symm
  have mem (i) := inc (g i).property
  choose u hit uniq using fun i ↦ witness _ (mem i)
  exact ⟨fun i ↦ (g i).val,u,fun i ↦ (sub (mem i)).1,fun i ↦ (sub (mem i)).2,hit,
    fun i j h ↦ g.injective (Subtype.ext (uniq i _ (mem j) h))⟩

end GroupOptimization.DeltaModularIP.Shared.Grid.Incidence

/-! # Consecutive slots with a common palette

Group the given intervals into as many equal blocks as the desired
length. Either each block uses every available type, or one block has a
strictly smaller palette and the argument repeats inside it.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Grid

namespace Palettes

variable {E : Type} {P : Set (Set E)} {k l : ℕ}

theorem group {f : E → ℕ} {g : ℕ → ℕ} (s : Slots P f g (l*k)) (pos : 0 < k) :
    Slots P f (fun i ↦ g (i*k)) l := by
  have inc : StrictMono (fun i : ℕ ↦ i*k) := fun _ _ h ↦ Nat.mul_lt_mul_of_pos_right h pos
  refine ⟨s.1.comp inc,?_⟩
  intro i hi
  obtain ⟨C,c,sub⟩ := s.2 _ (inc hi)
  refine ⟨C,c,fun e he ↦ ⟨(sub he).1,?_⟩⟩
  exact (sub he).2.trans_le (s.1.monotone (inc (Nat.lt_succ_self i)))

theorem block {f : E → ℕ} {g : ℕ → ℕ} (s : Slots P f g (l*k)) {i : ℕ} (hi : i < l) :
    Slots P f (fun j ↦ g (i*k+j)) k := by
  refine ⟨fun _ _ h ↦ s.1 (Nat.add_lt_add_left h _),?_⟩
  intro j hj
  have last := Nat.mul_le_mul_right k hi
  rw [Nat.succ_mul] at last
  exact s.2 (i*k+j) ((Nat.add_lt_add_left hj _).trans_le last)

theorem choose (t l c : ℕ) (pos : 0 < l) :
    ∃ k : ℕ, 0 < k ∧ ∀ {E : Type} (P : Set (Set E)) (R : Set E)
      (f : E → ℕ) (z : E → RowType t) (g : ℕ → ℕ),
      Slots P f g k → (palette R f z (g 0) (g k)).ncard ≤ c →
      ∃ g' Z, Slots P f g' l ∧ ∀ i < l, palette R f z (g' i) (g' (i+1)) = Z := by
  induction c with
  | zero =>
    refine ⟨l,pos,?_⟩
    intro E P R f z g s few
    refine ⟨g,∅,s,?_⟩
    intro i hi
    apply Set.eq_empty_of_subset_empty
    rintro _ ⟨e,⟨mem,lo,up⟩,rfl⟩
    exact (not_lt.mpr few) ((Set.ncard_pos (Set.toFinite _)).mpr
      ⟨z e,e,⟨mem,(s.1.monotone (Nat.zero_le i)).trans lo,
        up.trans_le (s.1.monotone hi)⟩,rfl⟩)
  | succ c ih =>
    obtain ⟨k,hk,prev⟩ := ih
    refine ⟨l*k,Nat.mul_pos pos hk,?_⟩
    intro E P R f z g s few
    let Z := palette R f z (g 0) (g (l*k))
    by_cases all : ∀ i < l, palette R f z (g (i*k)) (g ((i+1)*k)) = Z
    · exact ⟨_,Z,group s hk,all⟩
    obtain ⟨i,hi,miss⟩ := not_forall₂.mp all
    have strict : palette R f z (g (i*k)) (g ((i+1)*k)) ⊂ Z := by
      refine Set.ssubset_iff_subset_ne.mpr ⟨?_,miss⟩
      rintro _ ⟨e,⟨mem,lo,up⟩,rfl⟩
      exact ⟨e,⟨mem,(s.1.monotone (Nat.zero_le _)).trans lo,
        up.trans_le (s.1.monotone (Nat.mul_le_mul_right k hi))⟩,rfl⟩
    apply prev P R f z _ (block s hi)
    rw [Nat.add_zero,← Nat.succ_mul]
    exact Nat.le_of_lt_succ ((Set.ncard_lt_ncard strict).trans_le few)

end Palettes

theorem samePalette :
    open Finset Matrix Module Binary Function Relations Mark Block in
    open scoped Classical in
    ∀ t l : ℕ, ∃ k : ℕ, ∀ {E : Type} (P : Set (Set E)) (R : Set E)
      (f : E → ℕ) (z : E → RowType t) (g : ℕ → ℕ),
      Slots P f g k → ∃ g' Z, Slots P f g' l ∧
        ∀ i < l, palette R f z (g' i) (g' (i+1)) = Z := by
  intro t l
  rcases l.eq_zero_or_pos with rfl | pos
  · exact ⟨0,fun _ _ _ _ g s ↦ ⟨g,∅,s,fun _ hi ↦ (Nat.not_lt_zero _ hi).elim⟩⟩
  obtain ⟨k,_,pick⟩ := Palettes.choose t l (2^t) pos
  refine ⟨k,fun P R f z g s ↦ pick P R f z g s ?_⟩
  exact (Set.ncard_le_ncard (Set.subset_univ _)).trans (by simp [RowType])

end GroupOptimization.DeltaModularIP.Shared.Grid

/-! # Protecting a pair while retaining nullity -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Grid

open Finset Matrix Module Binary Function Relations Mark Block
open scoped Classical

variable {E : Type}

/-- Earlier pins are kept on the ground set as zeros. -/
def PairTest (U : Space E) (Y C D : Set E) (k : ℕ) : Prop :=
  Connects (center U (Y \ (C ∪ D))) C D k

/-- A set of ordered pairs. This avoids choosing representatives of
unordered pairs. -/
def tests (P : Set (Set E)) := {p : Set E × Set E | p.1 ∈ P ∧ p.2 ∈ P ∧ p.1 ≠ p.2}

end GroupOptimization.DeltaModularIP.Shared.Grid

end

/-! # Many long circuits with bounded orders -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Grid

open Finset Matrix Module Binary Function Relations Mark Block
open scoped Classical

variable {E : Type}

structure Reserved [Fintype E] (U : Space E) (P : Set (Set E)) (D : Set E) (m d : ℕ) : Prop
    extends Pieces P where
  off : Disjoint D (⋃₀ P)
  circuit : ∀ C ∈ P, Circuit U C
  big : ∀ C ∈ P, m < C.ncard
  joint : cutOrder (free U D) (⋃₀ P) ≤ d
  localCut : ∀ C ∈ P, cutOrder (free U D) C ≤ 2*d

end GroupOptimization.DeltaModularIP.Shared.Grid

end

/-! # Independent components at the endpoints of many pairs -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Grid

open Finset Matrix Module Binary Function Relations Mark Block
open scoped Classical

variable {E : Type}

/-- Coordinates outside Y in its span, with independent images on
each endpoint after quotienting out all the other summands. -/
structure PairColumns (U : Space E) (Y C D L : Set E) : Prop where
  off : Disjoint Y L
  span : L ⊆ hull U Y
  first : rk (center U (Y \ C)) L = L.ncard
  last : rk (center U (Y \ D)) L = L.ncard

structure Assigned (U : Space E) (Y : Set E) (K : Set (Set E × Set E))
    (L : Set E × Set E → Set E) (c : ℕ) : Prop where
  cols : ∀ q ∈ K, PairColumns U Y q.1 q.2 (L q)
  size : ∀ q ∈ K, (L q).ncard = c
  apart : ∀ p ∈ K, ∀ q ∈ K, p ≠ q → Disjoint (L p) (L q)

end GroupOptimization.DeltaModularIP.Shared.Grid

end

/-! # A shortest path yields the grid -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Grid

open Finset Matrix Module Binary Function Relations Mark Block
open scoped Classical

variable {T : Type}

structure PathEdges (F : Set (Set T)) (n : ℕ) (p : Fin (n+1) → T) : Prop where
  inj : Injective p
  mem : ∀ i, p i ∈ ⋃₀ F
  pairs : ∀ i : Fin n, ∃ D ∈ F, ∀ j, p j ∈ D ↔ j = i.castSucc ∨ j = i.succ

end GroupOptimization.DeltaModularIP.Shared.Grid

end

/-! # Partitioning each circuit by nonincident columns -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Grid

open Finset Matrix Module Binary Function Relations Mark Block
open scoped Classical

variable {E : Type}

/-- Express column e as a sum of generators in Y. -/
def Describes [Fintype E] (U : Space E) (Y L : Set E) (M : E → Set E) : Prop :=
  ∀ e ∈ L, e ∉ Y ∧ M e ⊆ Y ∧ Dep U (insert e (M e))

def used (L : Set E × Set E → Set E) (P : Set (Set E)) := ⋃₀ (L '' tests P)

def signsAt (M : E → Set E) (I : Set E) (x : E) := {e ∈ I | x ∈ M e}

def patternsAt (M : E → Set E) (I C : Set E) := signsAt M I '' C

def cellAt (M : E → Set E) (I C s : Set E) := {x ∈ C | signsAt M I x = s}

def varies (M : E → Set E) (C : Set E) (e : E) : Prop :=
  (C ∩ M e).Nonempty ∧ (C \ M e).Nonempty

def Visible (M : E → Set E) (I C : Set E) (e : E) : Prop :=
  ∃ s ∈ patternsAt M I C, varies M (cellAt M I C s) e

def FewCells (M : E → Set E) (L : Set E × Set E → Set E) (P : Set (Set E)) (a : ℕ) : Prop :=
  ∀ C ∈ P, (patternsAt M (used L (P \ {C})) C).ncard ≤ a

end GroupOptimization.DeltaModularIP.Shared.Grid

end

/-! # Shortest paths in the adjacency graph of the row types -/

namespace GroupOptimization.DeltaModularIP.Shared.Grid

open Finset
open scoped Classical

namespace Paths

variable {T : Type} {F : Set (Set T)} {v x y : T} {i j : ℕ} {D : Set T}

/-- Reachability in at most the given number of steps. -/
def ball (F : Set (Set T)) (v : T) : ℕ → Set T
  | 0 => {v}
  | i+1 => {x | ∃ y ∈ ball F v i, x ∈ insert y (adjacentTypes F y)}

theorem grow (h : x ∈ ball F v i) : x ∈ ball F v (i+1) :=
  ⟨x,h,Set.mem_insert _ _⟩

theorem mono (le : i ≤ j) : ball F v i ⊆ ball F v j := by
  induction j, le using Nat.le_induction with
  | base => exact Set.Subset.rfl
  | succ j _ ih => exact fun _ h ↦ grow (ih h)

theorem step (h : x ∈ ball F v i) (d : D ∈ F) (xd : x ∈ D) (yd : y ∈ D) :
    y ∈ ball F v (i+1) := by
  by_cases same : y = x
  · exact same.symm ▸ grow h
  exact ⟨x,h,.inr ⟨same,D,d,xd,yd⟩⟩

theorem inside (start : v ∈ ⋃₀ F) (i : ℕ) : ball F v i ⊆ ⋃₀ F := by
  induction i with
  | zero => exact Set.singleton_subset_iff.mpr start
  | succ i ih =>
    rintro x ⟨y,hy,(rfl|⟨_,D,d,_,xd⟩)⟩
    · exact ih hy
    exact ⟨D,d,xd⟩

theorem bound [Fintype T] {k : ℕ} (degree : ∀ v, (adjacentTypes F v).ncard ≤ k)
    (v : T) (i : ℕ) : (ball F v i).ncard ≤ (k+1)^i := by
  induction i with
  | zero => simp [ball]
  | succ i ih =>
    let near := fun x ↦ (insert x (adjacentTypes F x)).toFinset
    have count (x) (_ : x ∈ (ball F v i).toFinset) : (near x).card ≤ k+1 := by
      unfold near
      rw [Set.toFinset_card,← Nat.card_eq_fintype_card,Nat.card_coe_set_eq]
      exact (Set.ncard_insert_le _ _).trans (Nat.add_le_add_right (degree x) _)
    have cover : (ball F v (i+1)).toFinset ⊆ (ball F v i).toFinset.biUnion near := by
      intro x hx
      obtain ⟨y,hy,hxy⟩ := Set.mem_toFinset.mp hx
      exact mem_biUnion.mpr ⟨y,Set.mem_toFinset.mpr hy,Set.mem_toFinset.mpr hxy⟩
    have h := (card_le_card cover).trans (card_biUnion_le_card_mul _ near _ count)
    simp only [Set.toFinset_card,← Nat.card_eq_fintype_card,Nat.card_coe_set_eq] at h
    rw [pow_succ]
    exact h.trans (Nat.mul_le_mul_right _ ih)

structure AtDistance (F : Set (Set T)) (v : T) (i : ℕ) (x : T) : Prop where
  reached : x ∈ ball F v i
  new : ∀ j < i, x ∉ ball F v j

theorem AtDistance.near (a : AtDistance F v i x) (b : AtDistance F v j y)
    (d : D ∈ F) (xd : x ∈ D) (yd : y ∈ D) : j ≤ i+1 :=
  le_of_not_gt fun gt ↦ b.new _ gt (step a.reached d xd yd)

theorem AtDistance.previous (h : AtDistance F v (i+1) x) :
    ∃ y, AtDistance F v i y ∧ ∃ D ∈ F, y ∈ D ∧ x ∈ D := by
  obtain ⟨y,hy,edge⟩ := h.reached
  rcases edge with rfl|⟨_,D,d,yd,xd⟩
  · exact (h.new _ (Nat.lt_succ_self _) hy).elim
  exact ⟨y,⟨hy,fun j lt mem ↦ h.new _ (Nat.succ_lt_succ lt) (step mem d yd xd)⟩,
    D,d,yd,xd⟩

/-- Follow predecessors, storing the vertex at each distance. -/
theorem AtDistance.trace (h : AtDistance F v i x) :
    ∃ p : ℕ → T, p i = x ∧ (∀ j ≤ i, AtDistance F v j (p j)) ∧
      ∀ j < i, ∃ D ∈ F, p j ∈ D ∧ p (j+1) ∈ D := by
  induction i generalizing x with
  | zero =>
    refine ⟨fun _ ↦ x,rfl,?_,fun _ lt ↦ (Nat.not_lt_zero _ lt).elim⟩
    intro j hj
    rwa [Nat.eq_zero_of_le_zero hj]
  | succ i ih =>
    obtain ⟨y,prev,D,d,yd,xd⟩ := h.previous
    obtain ⟨p,last,dist,edges⟩ := ih prev
    let q := fun j ↦ if j ≤ i then p j else x
    have same (j : ℕ) (le : j ≤ i) : q j = p j := ite_eq_left le
    have endpt : q (i+1) = x := ite_eq_right (by omega)
    refine ⟨q,endpt,?_,?_⟩
    · intro j hj
      rcases lt_or_eq_of_le hj with lt|rfl
      · rw [same j (by omega)]
        exact dist _ (by omega)
      rwa [endpt]
    intro j hj
    rw [same j (by omega)]
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with lt|rfl
    · rw [same (j+1) lt]
      exact edges j lt
    rw [endpt,last]
    exact ⟨D,d,yd,xd⟩

/-- All vertices of an edge have distances differing by at most one. Thus
the edge witnessing a step cannot contain a third vertex of the path. -/
theorem AtDistance.path (h : AtDistance F v i x) (start : v ∈ ⋃₀ F) :
    ∃ p, PathEdges F i p := by
  obtain ⟨p,_,dist,edges⟩ := h.trace
  let q := fun j : Fin (i+1) ↦ p j.val
  have atD (j : Fin (i+1)) : AtDistance F v j.val (q j) := dist _ (Nat.le_of_lt_succ j.isLt)
  refine ⟨q,?_,fun j ↦ inside start _ (atD j).reached,?_⟩
  · intro a b eq
    rcases lt_trichotomy a b with lt|same|gt
    · exact ((atD b).new _ lt (eq ▸ (atD a).reached)).elim
    · exact same
    exact ((atD a).new _ gt (eq.symm ▸ (atD b).reached)).elim
  intro a
  obtain ⟨D,d,left,right⟩ := edges a.val a.isLt
  change q a.castSucc ∈ D at left
  change q a.succ ∈ D at right
  refine ⟨D,d,fun j ↦ ⟨fun hit ↦ ?_,?_⟩⟩
  · have hi := (atD a.castSucc).near (atD j) d left hit
    have lo := (atD j).near (atD a.succ) d hit right
    change j.val ≤ a.val+1 at hi
    change a.val+1 ≤ j.val+1 at lo
    rw [Fin.ext_iff,Fin.ext_iff]
    change j.val = a.val ∨ j.val = a.val+1
    omega
  rintro (rfl|rfl)
  · exact left
  exact right

end Paths

theorem longPath :
    open Matrix Module Binary Function Relations Mark Block in
    ∀ n k : ℕ, 1 ≤ n → ∃ m : ℕ, 1 ≤ m ∧
      ∀ {T : Type} [Fintype T] (F : Set (Set T)),
      ConnectedEdges F → (∀ v, (adjacentTypes F v).ncard ≤ k) → m ≤ (⋃₀ F).ncard →
      ∃ p, PathEdges F n p := by
  intro n k hn
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  refine ⟨(k+1)^i+1,by omega,?_⟩
  intro T _ F conn degree many
  obtain ⟨v,start⟩ := (Set.ncard_pos (Set.toFinite _)).mp
    (show 0 < (⋃₀ F).ncard by omega)
  have proper : Paths.ball F v i ⊂ ⋃₀ F := by
    refine ⟨Paths.inside start i,fun le ↦ ?_⟩
    have := (Set.ncard_le_ncard le).trans (Paths.bound degree v i)
    omega
  have root : v ∈ Paths.ball F v i := Paths.mono (Nat.zero_le i)
    (show v ∈ Paths.ball F v 0 from rfl)
  obtain ⟨D,d,⟨x,xd,hx⟩,⟨y,yd,out⟩⟩ := conn _ proper ⟨v,root⟩
  have last : Paths.AtDistance F v (i+1) y :=
    ⟨Paths.step hx d xd yd,fun _ lt h ↦ out (Paths.mono (Nat.le_of_lt_succ lt) h)⟩
  exact last.path start

end GroupOptimization.DeltaModularIP.Shared.Grid

/-! # Selecting cells on both sides of a complete bipartite graph -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Grid

open Finset Matrix Module Binary Function Relations Mark Block
open scoped Classical

variable {E : Type}

def nonincident (L : Set E × Set E → Set E) (P : Set (Set E)) (C : Set E) :=
  used L (P \ {C})

def VisiblePairs (M : E → Set E) (L : Set E × Set E → Set E) (P : Set (Set E)) : Prop :=
  ∀ C ∈ P, ∀ D ∈ P, C ≠ D → ∃ e ∈ L (C,D),
    Visible M (nonincident L P C) C e ∧ Visible M (nonincident L P D) D e

structure CellChoice (M : E → Set E) (I : Set E) (P A B : Set (Set E)) (W : Set E → Set E) :
    Prop where
  sub : A ∪ B ⊆ P
  sep : Disjoint A B
  cells : ∀ C ∈ A ∪ B, W C ⊆ C ∧ (W C).Nonempty
  edges : ∀ C ∈ A, ∀ D ∈ B, ∃ e ∈ I, varies M (W C) e ∧ varies M (W D) e ∧
    ∀ J ∈ A ∪ B, J ≠ C → J ≠ D → ¬ varies M (W J) e

end GroupOptimization.DeltaModularIP.Shared.Grid

end

/-! # A monochromatic rectangle in a coloring of ordered pairs -/

namespace GroupOptimization.DeltaModularIP.Shared.Grid

open Finset
open scoped Classical

private theorem single_color {T K : Type} [Fintype T] [Fintype K] [Nonempty K]
    (P : Set T) (color : T → K) (d : ℕ) (many : Fintype.card K * d ≤ P.ncard) :
    ∃ A ⊆ P, A.ncard = d ∧ ∃ i, ∀ x ∈ A, color x = i := by
  have size : (univ : Finset K).card * d ≤ P.toFinset.card := by
    rw [Set.toFinset_card,← Nat.card_eq_fintype_card,Nat.card_coe_set_eq,card_univ]
    exact many
  obtain ⟨i,_,large⟩ := exists_le_card_fiber_of_mul_le_card_of_maps_to
    (f := color) (fun _ _ ↦ mem_univ _) univ_nonempty size
  obtain ⟨A,sub,num⟩ := exists_subset_card_eq large
  exact ⟨A,fun _ hx ↦ Set.mem_toFinset.mp (mem_filter.mp (sub hx)).1,
    (Set.ncard_coe_finset _).trans num,i,fun _ hx ↦ (mem_filter.mp (sub hx)).2⟩

theorem rectangle :
    open Matrix Module Binary Function Relations Mark Block in
    ∀ a l r : ℕ, 1 ≤ a → 1 ≤ l → 1 ≤ r → ∃ m : ℕ,
      ∀ {T : Type} [Fintype T] (P : Set T) (color : T → T → Fin a),
        m ≤ P.ncard → ∃ A ⊆ P, ∃ B ⊆ P, Disjoint A B ∧ A.ncard = l ∧ B.ncard = r ∧
          ∃ i, ∀ x ∈ A, ∀ y ∈ B, color x y = i := by
  intro a l r pos _ _
  let _ : Nonempty (Fin a) := ⟨⟨0,pos⟩⟩
  refine ⟨a*l + a^(a*l)*r,?_⟩
  intro T _ P color many
  obtain ⟨X,sub,count⟩ := Set.exists_subset_card_eq (show a*l ≤ P.ncard by omega)
  let vector := fun y (x : X) ↦ color x.val y
  have size : Fintype.card (X → Fin a) * r ≤ (P \ X).ncard := by
    rw [Fintype.card_fun,Fintype.card_fin,← Nat.card_eq_fintype_card,Nat.card_coe_set_eq,count]
    have parts := Set.ncard_inter_add_ncard_sdiff_eq_ncard P X
    rw [Set.inter_eq_right.mpr sub] at parts
    omega
  obtain ⟨B,rest,num,v,agree⟩ := single_color _ vector _ size
  let pick := fun x ↦ if h : x ∈ X then v ⟨x,h⟩ else (⟨0,pos⟩ : Fin a)
  obtain ⟨A,inside,card,i,same⟩ := single_color X pick l (by rw [Fintype.card_fin,count])
  refine ⟨A,inside.trans sub,B,rest.trans Set.sdiff_subset,?_,card,num,i,?_⟩
  · exact Set.disjoint_left.mpr fun _ ha hb ↦ (rest hb).2 (inside ha)
  intro x hx y hy
  have eq := same x hx
  rw [show pick x = v ⟨x,inside hx⟩ from dite_eq_left (inside hx)] at eq
  exact (congrFun (agree y hy) ⟨x,inside hx⟩).trans eq

end GroupOptimization.DeltaModularIP.Shared.Grid

/-! # Coherent cells witnessing variation on the two endpoints of every pair -/

namespace GroupOptimization.DeltaModularIP.Shared.Grid

open Function
open scoped Classical

namespace Picking

variable {E : Type} [Fintype E] {M : E → Set E} {L : Set E × Set E → Set E}
    {Q : Set (Set E)} {a : ℕ}

theorem codes (small : FewCells M L Q a) :
    ∃ s : Set E → Fin a → Set E, ∀ C ∈ Q, ∀ e, Visible M (nonincident L Q C) C e →
      ∃ i, varies M (cellAt M (nonincident L Q C) C (s C i)) e := by
  have one (C : Set E) : ∃ s : Fin a → Set E, C ∈ Q →
      ∀ e, Visible M (nonincident L Q C) C e →
        ∃ i, varies M (cellAt M (nonincident L Q C) C (s i)) e := by
    by_cases c : C ∈ Q
    · let T := patternsAt M (nonincident L Q C) C
      have existsIndex : Nonempty (T ↪ Fin a) := by
        apply Embedding.nonempty_of_card_le
        rw [Fintype.card_fin,← Nat.card_eq_fintype_card,Nat.card_coe_set_eq]
        exact small C c
      obtain ⟨index⟩ := existsIndex
      refine ⟨extend index Subtype.val (fun _ ↦ ∅),?_⟩
      rintro _ e ⟨t,ht,hit⟩
      exact ⟨index ⟨t,ht⟩,by rw [index.injective.extend_apply]; exact hit⟩
    exact ⟨fun _ ↦ ∅,fun h ↦ (c h).elim⟩
  choose s ok using one
  exact ⟨s,ok⟩

omit [Fintype E] in
theorem constant {C I s : Set E} {e : E} (he : e ∈ I) :
    ¬ varies M (cellAt M I C s) e := by
  rintro ⟨⟨x,⟨_,hx⟩,yes⟩,y,⟨_,hy⟩,no⟩
  have mem : e ∈ signsAt M I y := (hx.trans hy.symm).subset ⟨he,yes⟩
  exact no mem.2

end Picking

theorem pickCells :
    open Finset Matrix Module Binary Relations Mark Block in
    ∀ a l r : ℕ, 1 ≤ a → 1 ≤ l → 1 ≤ r → ∃ m : ℕ,
      ∀ {E : Type} [Fintype E] (Q : Set (Set E)) (M : E → Set E)
        (L : Set E × Set E → Set E),
        m ≤ Q.ncard → FewCells M L Q a → VisiblePairs M L Q →
        ∃ (A B : Set (Set E)), ∃ W, A.ncard = l ∧ B.ncard = r ∧ CellChoice M (used L Q) Q A B W := by
  intro a l r pos hl hr
  obtain ⟨m,pick⟩ := rectangle (a*a) l r (Nat.mul_pos pos pos) hl hr
  refine ⟨m,?_⟩
  intro E _ Q M L many small visible
  obtain ⟨s,encode⟩ := Picking.codes small
  let cell := fun C i ↦ cellAt M (nonincident L Q C) C (s C i)
  have colorable (C D : Set E) : ∃ p : Fin a × Fin a, (C,D) ∈ tests Q →
      ∃ e ∈ L (C,D), varies M (cell C p.1) e ∧ varies M (cell D p.2) e := by
    by_cases h : (C,D) ∈ tests Q
    · obtain ⟨e,he,left,right⟩ := visible C h.1 D h.2.1 h.2.2
      obtain ⟨i,hi⟩ := encode C h.1 e left
      obtain ⟨j,hj⟩ := encode D h.2.1 e right
      exact ⟨(i,j),fun _ ↦ ⟨e,he,hi,hj⟩⟩
    exact ⟨(⟨0,pos⟩,⟨0,pos⟩),fun pair ↦ (h pair).elim⟩
  choose tag witnesses using colorable
  obtain ⟨A,aq,B,bq,sep,left,right,k,same⟩ :=
    pick Q (fun C D ↦ finProdFinEquiv (tag C D)) many
  let p : Fin a × Fin a := finProdFinEquiv.symm k
  let code := fun C ↦ if C ∈ A then p.1 else p.2
  let W := fun C ↦ cell C (code C)
  have edges (C : Set E) (c : C ∈ A) (D : Set E) (d : D ∈ B) :
      ∃ e ∈ used L Q, varies M (W C) e ∧ varies M (W D) e ∧
        ∀ J ∈ A ∪ B, J ≠ C → J ≠ D → ¬ varies M (W J) e := by
    have pair : (C,D) ∈ tests Q := ⟨aq c,bq d,fun eq ↦
      Set.disjoint_left.mp sep c ((show D = C from eq.symm) ▸ d)⟩
    have eq : tag C D = p := finProdFinEquiv.injective
      ((same C c D d).trans (finProdFinEquiv.apply_symm_apply k).symm)
    obtain ⟨e,he,vc,vd⟩ := witnesses C D pair
    rw [eq] at vc vd
    have lc : code C = p.1 := ite_eq_left c
    have rd : code D = p.2 := ite_eq_right (Set.disjoint_right.mp sep d)
    refine ⟨e,⟨L (C,D),⟨(C,D),pair,rfl⟩,he⟩,?_,?_,?_⟩
    · unfold W
      rwa [lc]
    · unfold W
      rwa [rd]
    intro J _ jc jd
    have test : (C,D) ∈ tests (Q \ {J}) := ⟨⟨aq c,jc.symm⟩,⟨bq d,jd.symm⟩,pair.2.2⟩
    exact Picking.constant (show e ∈ nonincident L Q J from ⟨L (C,D),⟨(C,D),test,rfl⟩,he⟩)
  refine ⟨A,B,W,left,right,Set.union_subset aq bq,sep,?_,edges⟩
  intro C c
  refine ⟨fun _ hx ↦ hx.1,?_⟩
  rcases c with c|c
  · obtain ⟨D,d⟩ := (Set.ncard_pos B.toFinite).mp (by omega)
    obtain ⟨_,_,v,_⟩ := edges C c D d
    exact v.1.mono Set.inter_subset_left
  obtain ⟨D,d⟩ := (Set.ncard_pos A.toFinite).mp (by omega)
  obtain ⟨_,_,_,v,_⟩ := edges D d C c
  exact v.1.mono Set.inter_subset_left

end GroupOptimization.DeltaModularIP.Shared.Grid

/-! # Avoiding forbidden entries in finite tuples

If every tuple fails, it can be recorded by a failing position, the
remaining tuple, and the index of one forbidden entry. Under the
cardinality hypothesis there are fewer records than tuples.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Grid.Choice

open Function
open scoped Classical

variable {T : Type} [Fintype T] {n d : ℕ} {P : Set T}

def values (x : Fin n → P) : Set T := Set.range fun i ↦ (x i).val

omit [Fintype T] in
theorem count (x : Fin n → P) : (values x).ncard ≤ n := by
  unfold values
  rw [← Nat.card_coe_set_eq]
  exact (Nat.card_le_card_of_surjective (Set.rangeFactorization _)
    Set.rangeFactorization_surjective).trans_eq (Nat.card_fin _)

theorem avoid (bad : (Fin n → P) → Set T) (bound : ∀ y, (bad y).ncard ≤ d)
    (large : (n+1)*d < P.ncard) :
    ∃ x : Fin (n+1) → P, ∀ i, (x i).val ∉ bad (x ∘ i.succAbove) := by
  by_contra! no
  choose atPos fails using no
  have index (y : Fin n → P) : Nonempty (bad y ↪ Fin d) := by
    apply Embedding.nonempty_of_card_le
    rw [Fintype.card_fin, ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
    exact bound y
  let idx := fun y ↦ (index y).some
  have compat {u v : Fin n → P} (eq : u = v) (t : T) (hu : t ∈ bad u) (hv : t ∈ bad v) :
      idx u ⟨t,hu⟩ = idx v ⟨t,hv⟩ := by subst v; rfl
  let tag (i : Fin (n+1)) (x : Fin (n+1) → P) (h : (x i).val ∈ bad (x ∘ i.succAbove)) :=
    idx (x ∘ i.succAbove) ⟨(x i).val,h⟩
  have decode (i : Fin (n+1)) (x y : Fin (n+1) → P)
      (hx : (x i).val ∈ bad (x ∘ i.succAbove))
      (hy : (y i).val ∈ bad (y ∘ i.succAbove))
      (rest : x ∘ i.succAbove = y ∘ i.succAbove) (same : tag i x hx = tag i y hy) : x = y := by
    funext j
    by_cases eq : j = i
    · subst j
      have mem : (x i).val ∈ bad (y ∘ i.succAbove) := rest ▸ hx
      unfold tag at same
      rw [compat rest _ hx mem] at same
      have base := Subtype.ext_iff.mp ((idx _).injective same)
      exact Subtype.ext base
    obtain ⟨k,rfl⟩ := Fin.exists_succAbove_eq eq
    exact congrFun rest k
  let code (x : Fin (n+1) → P) :=
    (atPos x, x ∘ (atPos x).succAbove, tag (atPos x) x (fails x))
  have inj : Injective code := by
    intro x y eq
    have same : atPos x = atPos y := congrArg Prod.fst eq
    have mem : (x (atPos y)).val ∈ bad (x ∘ (atPos y).succAbove) := same ▸ fails x
    have reform : code x = (atPos y,x ∘ (atPos y).succAbove,tag (atPos y) x mem) := by
      simp only [code,same]
    rw [reform] at eq
    exact decode _ _ _ mem (fails y) (congrArg (fun v ↦ v.2.1) eq)
      (congrArg (fun v ↦ v.2.2) eq)
  have le := Fintype.card_le_of_injective code inj
  simp only [Fintype.card_fun, Fintype.card_fin, Fintype.card_prod, pow_succ] at le
  rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card] at large
  have pos : 0 < Fintype.card P := by omega
  exact (Nat.mul_lt_mul_of_pos_left large (pow_pos pos n)).not_ge
    (le.trans_eq (by ring))

end GroupOptimization.DeltaModularIP.Shared.Grid.Choice

/-! # Choosing a set avoiding forbidden extensions

Treat repetitions as additional forbidden entries. The successful
tuple is then injective, and omitting an entry removes exactly one
element from its range.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Grid

open Choice

theorem avoidChoice :
    open Finset Matrix Module Binary Function Relations Mark Block in
    open scoped Classical in
    ∀ {T : Type} [Fintype T] (P : Set T) (B : Set T → Set T) (m d : ℕ),
      (∀ S ⊆ P, S.ncard ≤ m → (B S).ncard ≤ d) →
      m*(m+d) < P.ncard →
      ∃ Q ⊆ P, Q.ncard = m ∧ ∀ C ∈ Q, C ∉ B (Q \ {C}) := by
  intro T _ P B m d bound large
  cases m with
  | zero => exact ⟨∅,Set.empty_subset _,Set.ncard_empty _,fun _ h ↦ h.elim⟩
  | succ n =>
    let bad (y : Fin n → P) := values y ∪ B (values y)
    have small (y : Fin n → P) : (bad y).ncard ≤ n+1+d := by
      have sub : values y ⊆ P := Set.range_subset_iff.mpr fun i ↦ (y i).property
      have size := (Choice.count y).trans (Nat.le_succ _)
      exact (Set.ncard_union_le _ _).trans (Nat.add_le_add size (bound _ sub size))
    obtain ⟨x,good⟩ := Choice.avoid bad small large
    have fresh (i) : (x i).val ∉ values (x ∘ i.succAbove) :=
      fun hit ↦ good i (.inl hit)
    have inj : Function.Injective (fun i ↦ (x i).val) := by
      intro i j eq
      by_contra ne
      obtain ⟨k,rfl⟩ := Fin.exists_succAbove_eq (Ne.symm ne)
      exact fresh i ⟨k,eq.symm⟩
    refine ⟨values x,Set.range_subset_iff.mpr fun i ↦ (x i).property,?_,?_⟩
    · rw [values,Set.ncard_range_of_injective inj,Nat.card_fin]
    rintro _ ⟨i,rfl⟩
    have eq : values x \ {(x i).val} = values (x ∘ i.succAbove) := by
      apply Set.Subset.antisymm
      · rintro _ ⟨⟨j,rfl⟩,out⟩
        have ne : j ≠ i := fun same ↦ out (by rw [same]; exact rfl)
        obtain ⟨k,rfl⟩ := Fin.exists_succAbove_eq ne
        exact ⟨k,rfl⟩
      rintro _ ⟨k,rfl⟩
      exact ⟨⟨i.succAbove k,rfl⟩,fun same ↦ i.succAbove_ne k (inj same)⟩
    rw [eq]
    exact fun hit ↦ good i (.inr hit)

end GroupOptimization.DeltaModularIP.Shared.Grid

/-! # Complete bipartite families of circuits -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Grid

open Finset Matrix Module Binary Function Relations Mark Block
open scoped Classical

variable {E : Type}

def ProperPart (S C : Set E) := S ⊂ C ∧ S.Nonempty

structure Bipartite [Fintype E] (U : Space E) (A B : Set (Set E)) : Prop where
  sep : Disjoint A B
  direct : Direct U (A ∪ B)
  pairs : ∀ C ∈ A, ∀ D ∈ B, ∃ e ∉ ⋃₀ (A ∪ B), ∃ S T : Set E,
    ProperPart S C ∧ ProperPart T D ∧ Dep U (insert e (S ∪ T))

end GroupOptimization.DeltaModularIP.Shared.Grid

end

/-! # Uniform or distinct positions on a circuit -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Grid

open Finset Matrix Module Binary Function Relations Mark Block
open scoped Classical

variable {E T : Type}

/-- The same pair distinguishes every mask, or there is a distinct
witness for each mask, up to complementing that mask. -/
def ConstantPair (C : Set E) (M : T → Set E) (B : Set T) : Prop :=
  ∃ x ∈ C, ∃ y ∈ C, x ≠ y ∧ ∀ i ∈ B, (x ∈ M i ↔ y ∉ M i)

def DistinctUnits (C : Set E) (M : T → Set E) (B : Set T) : Prop :=
  ∃ p : T → E, Set.MapsTo p B C ∧ Set.InjOn p B ∧
    ∀ i ∈ B, ∀ j ∈ B, i ≠ j → (p i ∈ M i ↔ p j ∉ M i)

def Uniform (C : Set E) (M : T → Set E) (B : Set T) (common : Bool) : Prop :=
  if common then ConstantPair C M B else DistinctUnits C M B

end GroupOptimization.DeltaModularIP.Shared.Grid

end

/-! # Distinguishing masks and thinning a uniform family -/

namespace GroupOptimization.DeltaModularIP.Shared.Grid

open Function Finset
open scoped Classical

variable {E T : Type} {C : Set E} {M : T → Set E} {A B : Set T} {u : Bool}

theorem Uniform.mono (h : Uniform C M B u) (sub : A ⊆ B) : Uniform C M A u := by
  cases u <;> simp only [Uniform,Bool.false_eq_true,↓reduceIte] at h ⊢
  · obtain ⟨p,mem,inj,diff⟩ := h
    exact ⟨p,fun _ i ↦ mem (sub i),inj.mono sub,fun _ i _ j ↦ diff _ (sub i) _ (sub j)⟩
  obtain ⟨x,hx,y,hy,ne,diff⟩ := h
  exact ⟨x,hx,y,hy,ne,fun _ i ↦ diff _ (sub i)⟩

theorem twoMasks :
    open Matrix Module Binary Relations Mark Block in
    ∀ {E : Type} (C S T : Set E), ProperPart S C → ProperPart T C →
      ∃ x ∈ C, ∃ y ∈ C, x ≠ y ∧ (x ∈ S ↔ y ∉ S) ∧ (x ∈ T ↔ y ∉ T) := by
  intro E C S T s t
  obtain ⟨x,xs⟩ := s.2
  obtain ⟨y,yc,ys⟩ := Set.not_subset.mp s.1.2
  have xc := s.1.1 xs
  have opposite (a b : E) (ha : a ∈ S) (hb : b ∉ S) : a ≠ b ∧ (a ∈ S ↔ b ∉ S) :=
    ⟨fun eq ↦ hb (eq ▸ ha),iff_of_true ha hb⟩
  by_cases diff : x ∈ T ↔ y ∉ T
  · exact ⟨x,xc,y,yc,(opposite _ _ xs ys).1,(opposite _ _ xs ys).2,diff⟩
  have other : ∃ z ∈ C, x ∈ T ↔ z ∉ T := by
    by_cases xt : x ∈ T
    · obtain ⟨z,zc,zt⟩ := Set.not_subset.mp t.1.2
      exact ⟨z,zc,iff_of_true xt zt⟩
    obtain ⟨z,zt⟩ := t.2
    exact ⟨z,t.1.1 zt,by tauto⟩
  obtain ⟨z,zc,zt⟩ := other
  by_cases zs : z ∈ S
  · exact ⟨z,zc,y,yc,(opposite _ _ zs ys).1,(opposite _ _ zs ys).2,by tauto⟩
  exact ⟨x,xc,z,zc,(opposite _ _ xs zs).1,(opposite _ _ xs zs).2,zt⟩

namespace Thinning

theorem common [Fintype T] {K : Type} [Fintype K] [Nonempty K] (B : Set T)
    (color : T → K) (b : ℕ) (many : Fintype.card K * b ≤ B.ncard) :
    ∃ Q ⊆ B, Q.ncard = b ∧ ∃ k, ∀ i ∈ Q, color i = k := by
  have size : (univ : Finset K).card * b ≤ B.toFinset.card := by
    rw [Set.toFinset_card,← Nat.card_eq_fintype_card,Nat.card_coe_set_eq,card_univ]
    exact many
  obtain ⟨k,_,large⟩ := exists_le_card_fiber_of_mul_le_card_of_maps_to
    (f := color) (fun _ _ ↦ mem_univ _) univ_nonempty size
  obtain ⟨Q,sub,num⟩ := exists_subset_card_eq large
  exact ⟨Q,fun _ hi ↦ Set.mem_toFinset.mp (mem_filter.mp (sub hi)).1,
    (Set.ncard_coe_finset _).trans num,k,fun _ hi ↦ (mem_filter.mp (sub hi)).2⟩

def splits (S : Set E) (R : Set E) : Prop :=
  (∃ x ∈ S, x ∈ R) ∧ ∃ y ∈ S, y ∉ R

/-- If removing a position destroys variation, it has the unique value
different from every other position. -/
theorem essential {S R : Set E} {x : E} (both : splits S R)
    (lost : ¬ splits (S \ {x}) R) (y : E) (hy : y ∈ S) (ne : y ≠ x) :
    x ∈ R ↔ y ∉ R := by
  obtain ⟨⟨a,ha,yes⟩,b,hb,no⟩ := both
  constructor
  · intro xr yr
    have diff : b ≠ x := fun eq ↦ no (eq.symm ▸ xr)
    exact lost ⟨⟨y,⟨hy,ne⟩,yr⟩,b,⟨hb,diff⟩,no⟩
  intro yr
  by_contra xr
  have diff : a ≠ x := fun eq ↦ xr (eq ▸ yes)
  exact lost ⟨⟨a,⟨ha,diff⟩,yes⟩,y,⟨hy,ne⟩,yr⟩

end Thinning

end GroupOptimization.DeltaModularIP.Shared.Grid

/-! # Essential positions of the masks on one circuit -/

namespace GroupOptimization.DeltaModularIP.Shared.Grid

open Function
open scoped Classical

namespace Thinning

variable {E T : Type} [Fintype E] [Fintype T] {C S : Set E} {M : T → Set E}
    {B : Set T} {b : ℕ}

theorem small (sub : S ⊆ C) (all : ∀ i ∈ B, splits S (M i)) (pos : 3 ≤ b)
    (many : b * 2^b ≤ B.ncard) (few : S.ncard < b) :
    ∃ Q ⊆ B, Q.ncard = b ∧ ConstantPair C M Q := by
  let code (i : T) := {x : S | x.val ∈ M i}
  have size : Fintype.card (Set S) * b ≤ B.ncard := by
    rw [Fintype.card_set,← Nat.card_eq_fintype_card,Nat.card_coe_set_eq,mul_comm]
    exact (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) few.le)).trans many
  obtain ⟨Q,qb,count,k,color⟩ := common B code b size
  obtain ⟨i,hi⟩ := (Set.ncard_pos Q.toFinite).mp (by omega)
  obtain ⟨⟨x,xs,yes⟩,y,ys,no⟩ := all i (qb hi)
  refine ⟨Q,qb,count,x,sub xs,y,sub ys,fun eq ↦ no (eq ▸ yes),?_⟩
  intro j hj
  have same := (color i hi).trans (color j hj).symm
  have sameAt (z : S) : z.val ∈ M i ↔ z.val ∈ M j := Set.ext_iff.mp same z
  exact iff_of_true ((sameAt ⟨x,xs⟩).mp yes) (fun mem ↦ no ((sameAt ⟨y,ys⟩).mpr mem))

omit [Fintype T] in
theorem large (sub : S ⊆ C) (pos : 3 ≤ b) (big : b ≤ S.ncard)
    (unique : ∀ x : S, ∃ i ∈ B, ∀ y ∈ S, y ≠ x.val → (x.val ∈ M i ↔ y ∉ M i)) :
    ∃ Q ⊆ B, Q.ncard = b ∧ DistinctUnits C M Q := by
  choose f fb diff using unique
  have inj : Injective f := by
    intro x y eq
    apply Subtype.ext
    by_contra ne
    have outside : ¬ S ⊆ {x.val,y.val} := by
      intro le
      have count := (Set.ncard_le_ncard le).trans (Set.ncard_insert_le _ _)
      rw [Set.ncard_singleton] at count
      omega
    obtain ⟨z,zs,miss⟩ := Set.not_subset.mp outside
    have xy := diff x y.val y.property (fun h ↦ ne h.symm)
    have xz := diff x z zs (fun h ↦ miss (.inl h))
    have yz := diff y z zs (fun h ↦ miss (.inr h))
    rw [eq] at xy xz
    tauto
  have count : b ≤ (Set.range f).ncard := by
    rw [Set.ncard_range_of_injective inj,Nat.card_coe_set_eq]
    exact big
  obtain ⟨Q,inside,size⟩ := Set.exists_subset_card_eq count
  obtain ⟨x₀,hx⟩ := (Set.ncard_pos S.toFinite).mp (by omega)
  let p : T → E := extend f Subtype.val (fun _ ↦ x₀)
  have read (x : S) : p (f x) = x.val := inj.extend_apply _ _ x
  have qb : Q ⊆ B := by
    intro i hi
    obtain ⟨x,rfl⟩ := inside hi
    exact fb x
  refine ⟨Q,qb,size,p,?_,?_,?_⟩
  · intro i hi
    obtain ⟨x,rfl⟩ := inside hi
    rw [read]
    exact sub x.property
  · intro i hi j hj eq
    obtain ⟨x,rfl⟩ := inside hi
    obtain ⟨y,rfl⟩ := inside hj
    rw [read,read] at eq
    exact congrArg f (Subtype.ext eq)
  intro i hi j hj ne
  obtain ⟨x,rfl⟩ := inside hi
  obtain ⟨y,rfl⟩ := inside hj
  rw [read,read]
  exact diff x y.val y.property (fun eq ↦ ne (congrArg f (Subtype.ext eq.symm)))

end Thinning

theorem oneSide :
    open Finset Matrix Module Binary Relations Mark Block in
    ∀ {E T : Type} [Fintype E] [Fintype T] (C : Set E) (M : T → Set E) (B : Set T) (b : ℕ),
      3 ≤ b → b * 2^b ≤ B.ncard → (∀ i ∈ B, ProperPart (M i) C) →
      ∃ Q ⊆ B, Q.ncard = b ∧ ∃ common, Uniform C M Q common := by
  intro E T _ _ C M B b pos many proper
  let family := {S | S ⊆ C ∧ ∀ i ∈ B, Thinning.splits S (M i)}
  have start : C ∈ family := by
    refine ⟨Set.Subset.rfl,?_⟩
    intro i hi
    obtain ⟨⟨sub,miss⟩,x,hx⟩ := proper i hi
    exact ⟨⟨x,sub hx,hx⟩,Set.not_subset.mp miss⟩
  obtain ⟨S,⟨sub,all⟩,least⟩ := Set.exists_min_image family Set.ncard family.toFinite ⟨_,start⟩
  rcases lt_or_ge S.ncard b with few|big
  · obtain ⟨Q,qb,num,pair⟩ := Thinning.small sub all pos many few
    exact ⟨Q,qb,num,true,pair⟩
  have unique (x : S) : ∃ i ∈ B, ∀ y ∈ S, y ≠ x.val → (x.val ∈ M i ↔ y ∉ M i) := by
    have fail : ¬ ∀ i ∈ B, Thinning.splits (S \ {x.val}) (M i) := by
      intro keep
      have strict : S \ {x.val} ⊂ S := ⟨Set.sdiff_subset,fun le ↦ (le x.property).2 rfl⟩
      exact (Set.ncard_lt_ncard strict).not_ge (least _ ⟨strict.1.trans sub,keep⟩)
    push Not at fail
    obtain ⟨i,hi,bad⟩ := fail
    exact ⟨i,hi,Thinning.essential (all i hi) bad⟩
  obtain ⟨Q,qb,num,units⟩ := Thinning.large sub pos big unique
  exact ⟨Q,qb,num,false,units⟩

end GroupOptimization.DeltaModularIP.Shared.Grid

/-! # Repeated thinning of a common list of right indices -/

namespace GroupOptimization.DeltaModularIP.Shared.Grid

open scoped Classical

namespace Thinning

/-- Process a left circuit, then recurse on the remaining circuits.
The first circuit's outcome persists under all further restrictions. -/
theorem repeat_choice (m b : ℕ) (pos : 3 ≤ b) :
    ∃ r : ℕ, b ≤ r ∧
      ∀ {E T : Type} [Fintype E] [Fintype T] (A : Set (Set E)) (B : Set T)
        (M : Set E → T → Set E),
        A.ncard = m → B.ncard = r → (∀ C ∈ A, ∀ i ∈ B, ProperPart (M C i) C) →
        ∃ Q ⊆ B, Q.ncard = b ∧ ∀ C ∈ A, ∃ u, Uniform C (M C) Q u := by
  induction m with
  | zero =>
    refine ⟨b,le_rfl,?_⟩
    intro E T _ _ A B M empty count _
    refine ⟨B,Set.Subset.rfl,count,?_⟩
    intro C c
    have := (Set.ncard_pos A.toFinite).mpr ⟨C,c⟩
    omega
  | succ m ih =>
    obtain ⟨r,br,more⟩ := ih
    refine ⟨r * 2^r,br.trans (Nat.le_mul_of_pos_right _ (by positivity)),?_⟩
    intro E T _ _ A B M size count proper
    obtain ⟨C,c⟩ := (Set.ncard_pos A.toFinite).mp (by omega)
    obtain ⟨R,rb,num,u,uniform⟩ := oneSide C (M C) B r (pos.trans br) count.ge (proper C c)
    have left : (A \ {C}).ncard = m := by
      rw [Set.ncard_sdiff_singleton_of_mem c,size]
      omega
    obtain ⟨Q,qr,out,all⟩ := more (A \ {C}) R M left num
      (fun D d i hi ↦ proper D d.1 i (rb hi))
    refine ⟨Q,qr.trans rb,out,?_⟩
    intro D d
    by_cases eq : D = C
    · subst D
      exact ⟨u,uniform.mono qr⟩
    exact all D ⟨d,eq⟩

end Thinning

theorem bothSides :
    open Finset Matrix Module Binary Function Relations Mark Block in
    ∀ l b : ℕ, 1 ≤ l → 3 ≤ b → ∃ r : ℕ, 1 ≤ r ∧
      ∀ {E T : Type} [Fintype E] [Fintype T] (A : Set (Set E)) (B : Set T)
        (M : Set E → T → Set E),
        A.ncard = 2*l → B.ncard = r → (∀ C ∈ A, ∀ i ∈ B, ProperPart (M C i) C) →
        ∃ L ⊆ A, ∃ Q ⊆ B, L.ncard = l ∧ Q.ncard = b ∧
          ∃ common, ∀ C ∈ L, Uniform C (M C) Q common := by
  intro l b _ pos
  obtain ⟨r,br,choose⟩ := Thinning.repeat_choice (2*l) b pos
  refine ⟨r,by omega,?_⟩
  intro E T _ _ A B M size count proper
  obtain ⟨Q,qb,num,all⟩ := choose A B M size count proper
  choose! color good using all
  obtain ⟨L,la,n,u,same⟩ := Thinning.common A color l (by rw [Fintype.card_bool,size])
  refine ⟨L,la,Q,qb,n,num,u,?_⟩
  intro C c
  rw [← same C c]
  exact good C (la c)

end GroupOptimization.DeltaModularIP.Shared.Grid

/-! # Local equations after pinning coordinates of disjoint circuits -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Grid

open Finset Matrix Module Binary Function Relations Mark Block
open scoped Classical

variable {E T : Type} [Fintype E] [Fintype T]

def Mode (common : Bool) (y : Bits T) : Prop :=
  if common then ∀ i j, y i = y j else ∑ i, y i = 0

/-- An even word supported inside the retained part of a circuit.
No condition is imposed outside this circuit. -/
def Allows (C K : Set E) (x : Bits E) : Prop :=
  response x C = 0 ∧ ∀ i ∈ C \ K, x i = 0

structure Gate (C K : Set E) (N : T → Set E) (p : T → E) (common : Bool) : Prop where
  inside : K ⊆ C
  spot : ∀ i, p i ∈ K
  eval : ∀ x : Bits E, Allows C K x → ∀ i, response x (N i) = x (p i)
  mode : ∀ x : Bits E, Allows C K x → Mode common (x ∘ p)
  realize : ∀ y, Mode common y → ∃ x : Bits E, Allows C K x ∧ ∀ i, x (p i) = y i

end GroupOptimization.DeltaModularIP.Shared.Grid

end

/-! # Evaluating a mask on the retained positions

A mask singling out one retained position reads its bit. Its complement
does too, since the sum over the circuit vanishes.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Grid.Gates

open Relations Finset
open scoped Classical

variable {E : Type} [Fintype E] {C K S : Set E} {i j : E} {x : Bits E}

theorem restrict (sub : K ⊆ C) (zero : ∀ i ∈ C \ K, x i = 0) :
    response x C = response x K := by
  have h := Last.restrict x zero
  rwa [Set.inter_eq_right.mpr sub,eq_comm] at h

theorem one (allow : Allows C K x) (sub : S ⊆ C) (mem : i ∈ S)
    (only : ∀ j ∈ K, i ≠ j → j ∉ S) : response x S = x i := by
  have zero : ∀ j ∈ S \ {i}, x j = 0 := by
    rintro j ⟨js,ne⟩
    exact allow.2 j ⟨sub js,fun hit ↦ only j hit (Ne.symm ne) js⟩
  rw [restrict (Set.singleton_subset_iff.mpr mem) zero]
  unfold response
  trans ∑ e ∈ ({i} : Finset E), x e
  · apply sum_congr _ (fun _ _ ↦ rfl)
    ext
    simp
  rw [sum_singleton]

theorem read (allow : Allows C K x) (sub : S ⊆ C) (hi : i ∈ C)
    (diff : ∀ j ∈ K, i ≠ j → (i ∈ S ↔ j ∉ S)) : response x S = x i := by
  by_cases hit : i ∈ S
  · exact one allow sub hit fun j hj ne ↦ (diff j hj ne).mp hit
  have other : response x (C \ S) = x i := by
    refine one allow Set.sdiff_subset ⟨hi,hit⟩ ?_
    exact fun j hj ne m ↦ hit ((diff j hj ne).mpr m.2)
  have total := allow.1
  rw [Last.decompose x C S,Set.inter_eq_right.mpr sub,other] at total
  exact (by decide : ∀ a b : ZMod 2, a+b = 0 → a = b) _ _ total

theorem pair_read (allow : Allows C {i,j} x) (sub : S ⊆ C) (hi : i ∈ C)
    (diff : i ∈ S ↔ j ∉ S) : response x S = x i := by
  apply read allow sub hi
  rintro k (rfl|mem) ne
  · exact (ne rfl).elim
  exact (show k = j from mem).symm ▸ diff

omit [Fintype E] in
theorem pair_inside (hi : i ∈ C) (hj : j ∈ C) : ({i,j} : Set E) ⊆ C :=
  Set.insert_subset hi (Set.singleton_subset_iff.mpr hj)

theorem realize_pair (hi : i ∈ C) (hj : j ∈ C) (ne : i ≠ j) (b : ZMod 2) :
    ∃ x : Bits E, Allows C {i,j} x ∧ x i = b := by
  let x := ({i,j} : Set E).indicator (fun _ ↦ b)
  have off : ∀ k ∈ C \ {i,j}, x k = 0 := fun _ m ↦ Set.indicator_of_notMem m.2 _
  have xi : x i = b := Set.indicator_of_mem (Set.mem_insert _ _) _
  have xj : x j = b := Set.indicator_of_mem (by simp) _
  refine ⟨x,⟨?_,off⟩,xi⟩
  rw [restrict (pair_inside hi hj) off]
  unfold response
  trans ∑ e ∈ ({i,j} : Finset E), x e
  · apply sum_congr _ (fun _ _ ↦ rfl)
    ext
    simp
  rw [sum_pair ne,xi,xj]
  exact (by decide : ∀ a : ZMod 2, a+a = 0) b

end GroupOptimization.DeltaModularIP.Shared.Grid.Gates

/-! # Common and independent positions in the local gates -/

namespace GroupOptimization.DeltaModularIP.Shared.Grid

open Relations Function Finset
open scoped Classical

namespace Gates

variable {E : Type} [Fintype E] {C : Set E} {k : ℕ} {p : Fin k → E}

theorem sum_range (inj : Injective p) (x : Bits E) :
    response x (Set.range p) = ∑ i, x (p i) := by
  unfold response
  trans ∑ e ∈ univ.image p, x e
  · apply sum_congr _ (fun _ _ ↦ rfl)
    ext
    simp
  exact sum_image inj.injOn

theorem realize_range (sub : Set.range p ⊆ C) (inj : Injective p)
    (y : Bits (Fin k)) (zero : ∑ i, y i = 0) :
    ∃ x : Bits E, Allows C (Set.range p) x ∧ ∀ i, x (p i) = y i := by
  let x : Bits E := Function.extend p y 0
  have eq (i) : x (p i) = y i := inj.extend_apply _ _ _
  have off : ∀ e ∈ C \ Set.range p, x e = 0 := by
    intro e he
    exact Function.extend_apply' _ _ _ he.2
  refine ⟨x,⟨?_,off⟩,eq⟩
  rw [restrict sub off,sum_range inj]
  simp only [eq,zero]

theorem constant (y : Bits (Fin k)) (same : ∀ i j, y i = y j) :
    ∃ b, ∀ i, b = y i := by
  by_cases ne : Nonempty (Fin k)
  · exact ⟨y ne.some,same ne.some⟩
  exact ⟨0,fun i ↦ (ne ⟨i⟩).elim⟩

end Gates

theorem leftGate :
    open Matrix Module Binary Mark Block in
    ∀ {E T : Type} [Fintype E] [Fintype T] (C : Set E) (M : T → Set E) (Q : Set T)
      (common : Bool) {k : ℕ} (d : Fin k → T), Uniform C M Q common →
      Injective d → (∀ i, d i ∈ Q) → (∀ i, ProperPart (M (d i)) C) →
      ∃ (K : Set E) (p : Fin k → E), Gate C K (M ∘ d) p common := by
  intro E T _ _ C M Q common k d uni inj mem part
  cases common with
  | false =>
    have units : DistinctUnits C M Q := uni
    obtain ⟨p,into,unique,diff⟩ := units
    have sub : Set.range (p ∘ d) ⊆ C := Set.range_subset_iff.mpr fun i ↦ into (mem i)
    have one : Injective (p ∘ d) := fun i j eq ↦ inj (unique (mem i) (mem j) eq)
    refine ⟨_,p ∘ d,sub,fun i ↦ Set.mem_range_self i,?_,?_,?_⟩
    · intro x allow i
      apply Gates.read allow (part i).1.1 (into (mem i))
      rintro _ ⟨j,rfl⟩ ne
      exact diff _ (mem i) _ (mem j) (fun eq ↦ ne (congrArg p eq))
    · intro x allow
      change ∑ i, x ((p ∘ d) i) = 0
      rw [← Gates.sum_range one, ← Gates.restrict sub allow.2]
      exact allow.1
    exact fun y zero ↦ Gates.realize_range sub one y zero
  | true =>
    have pair : ConstantPair C M Q := uni
    obtain ⟨a,ha,b,hb,ne,diff⟩ := pair
    refine ⟨{a,b},fun _ ↦ a,Gates.pair_inside ha hb,fun _ ↦ Set.mem_insert _ _,?_,?_,?_⟩
    · exact fun x allow i ↦ Gates.pair_read allow (part i).1.1 ha (diff _ (mem i))
    · exact fun _ _ _ _ ↦ rfl
    intro y same
    obtain ⟨v,eq⟩ := Gates.constant y same
    obtain ⟨x,allow,read⟩ := Gates.realize_pair ha hb ne v
    exact ⟨x,allow,fun i ↦ read.trans (eq i)⟩

theorem rightGate_of_twoMasks (h : (
    open Matrix Module Binary Mark Block in
    ∀ {E : Type} (C S T : Set E), ProperPart S C → ProperPart T C →
      ∃ x ∈ C, ∃ y ∈ C, x ≠ y ∧ (x ∈ S ↔ y ∉ S) ∧ (x ∈ T ↔ y ∉ T))) :
    open Matrix Module Binary Mark Block in
    ∀ {E : Type} [Fintype E] (C S T : Set E), ProperPart S C → ProperPart T C →
      ∃ K ⊆ C, ∃ x ∈ K, (∀ w : Bits E, Allows C K w → response w S = w x ∧ response w T = w x) ∧
        ∀ b : ZMod 2, ∃ w, Allows C K w ∧ w x = b := by
  intro E _ C S T s t
  obtain ⟨a,ha,b,hb,ne,left,right⟩ := h C S T s t
  exact ⟨{a,b},Gates.pair_inside ha hb,a,Set.mem_insert _ _,
    fun _ allow ↦ ⟨Gates.pair_read allow s.1.1 ha left,Gates.pair_read allow t.1.1 ha right⟩,
    Gates.realize_pair ha hb ne⟩

end GroupOptimization.DeltaModularIP.Shared.Grid

/-! # A common bit for two masks on a right circuit -/

namespace GroupOptimization.DeltaModularIP.Shared.Grid

theorem rightGate :
    open Finset Matrix Module Binary Function Relations Mark Block in
    open scoped Classical in
    ∀ {E : Type} [Fintype E] (C S T : Set E), ProperPart S C → ProperPart T C →
      ∃ K ⊆ C, ∃ x ∈ K, (∀ w : Bits E, Allows C K w → response w S = w x ∧ response w T = w x) ∧
        ∀ b : ZMod 2, ∃ w, Allows C K w ∧ w x = b := rightGate_of_twoMasks twoMasks

end GroupOptimization.DeltaModularIP.Shared.Grid

/-! # The binary equations on a complete bipartite graph of retained labels -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Grid

open Finset Matrix Module Binary Function Relations Mark Block
open scoped Classical

variable {E : Type} [Fintype E] {k : ℕ}

abbrev Board (k : ℕ) := Fin k × Fin k

def Fits (common : Bool) (a b : Bits (Board k)) : Prop :=
  (∀ i, Mode common (fun j ↦ a (i,j))) ∧ (∀ j, Mode common (fun i ↦ b (i,j)))

/-- Two labels per edge, each joining its own endpoint to a free bit.
All assignments satisfying the local parity or equality conditions lift. -/
def HasCode (U : Space E) (k : ℕ) (common : Bool) : Prop :=
  ∃ r p q : Board k → E,
    (∀ x ∈ U, ∃ a b, Fits common a b ∧ ∀ z,
      x (p z) = a z + x (r z) ∧ x (q z) = b z + x (r z)) ∧
    (∀ a b u : Bits (Board k), Fits common a b → ∃ x ∈ U, ∀ z,
      x (r z) = u z ∧ x (p z) = a z + u z ∧ x (q z) = b z + u z)

end GroupOptimization.DeltaModularIP.Shared.Grid

end

/-! # Local data needed for the final binary projection -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Grid

open Finset Matrix Module Binary Function Relations Mark Block
open scoped Classical

variable {E : Type} [Fintype E] {k : ℕ}

abbrev Ends (k : ℕ) := Fin k ⊕ Fin k

def edge (v : Ends k) (t : Fin k) : Board k := Sum.elim (fun i ↦ (i,t)) (fun j ↦ (t,j)) v

/-- Disjoint circuits indexed by vertices and by edges. Each incidence
label reads the sum of one allowed bit on each incident circuit. -/
structure Ports (U : Space E) (common : Bool) (C : Ends k → Set E) (D : Board k → Set E)
    (K : Ends k → Set E) (L : Board k → Set E) (p : Ends k → Fin k → E)
    (r : Board k → E) (e : Ends k → Fin k → E) : Prop where
  inj : Injective (Sum.elim C D)
  dir : Direct U (Set.range (Sum.elim C D))
  left : ∀ v t, p v t ∈ C v
  right : ∀ z, r z ∈ D z
  mode : ∀ v x, Allows (C v) (K v) x → Mode common (x ∘ p v)
  read : ∀ v t, ∀ x ∈ U, Allows (C v) (K v) x → Allows (D (edge v t)) (L (edge v t)) x →
    x (e v t) = x (p v t) + x (r (edge v t))
  realize : ∀ v y, Mode common y → ∃ x : Bits E, Allows (C v) (K v) x ∧ ∀ t, x (p v t) = y t
  free : ∀ z (b : ZMod 2), ∃ x : Bits E, Allows (D z) (L z) x ∧ x (r z) = b

end GroupOptimization.DeltaModularIP.Shared.Grid

end
