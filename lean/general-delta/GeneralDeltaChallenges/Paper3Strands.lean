import GeneralDeltaChallenges.Grid
import Mathlib.Data.Set.Card

/-!
# Lemma 3.15. Abstract finite matroids, with no representability assumption

We use the rank axioms on a finite set. A contraction keeps the
contracted elements as loops. The grid exclusion is stated using
its graphic closure operator. An edge is in the closure exactly
when its endpoints are on the same side of every cut that avoids
the given set of edges. Closure determines a finite matroid.
-/

noncomputable section

set_option autoImplicit false

namespace GroupOptimization.GeneralDeltaIP.Paper.S3

namespace Strand

open scoped Classical

variable {E : Type}

structure Rank (E : Type) where
  rk : Set E → ℕ
  mono : Monotone rk
  card : ∀ X, rk X ≤ X.ncard
  submod : ∀ X Y, rk (X ∪ Y) + rk (X ∩ Y) ≤ rk X + rk Y

abbrev Fn (E : Type) := Set E → ℕ

def contractRank (r : Fn E) (C X : Set E) := r (X ∪ C) - r C
def dualOn (r : Fn E) (G X : Set E) := (G ∩ X).ncard + r (G \ X) - r G
def localConn (r : Fn E) (X Y : Set E) := r X + r Y - r (X ∪ Y)
def cut (r : Fn E) (G X : Set E) := r X + r (G \ X) - r G

def Simple (r : Fn E) (D : Set E) :=
  (∀ e ∈ D, r {e} = 1) ∧ ∀ x ∈ D, ∀ y ∈ D, x ≠ y → r {x,y} = 2

def first {t : ℕ} : Grid.Edge t → Grid.Vertex t :=
  Sum.elim (fun e ↦ (e.1.castSucc,e.2)) (fun e ↦ (e.1,e.2.castSucc))

def last {t : ℕ} : Grid.Edge t → Grid.Vertex t :=
  Sum.elim (fun e ↦ (e.1.succ,e.2)) (fun e ↦ (e.1,e.2.succ))

def GridClosure (t : ℕ) (X : Set (Grid.Edge t)) (e : Grid.Edge t) :=
  ∀ A : Set (Grid.Vertex t), (∀ j ∈ X, first j ∈ A ↔ last j ∈ A) →
    (first e ∈ A ↔ last e ∈ A)

def GridOn (r : Fn E) (t : ℕ) (f : Grid.Edge t → E) :=
  Function.Injective f ∧ ∀ X e,
    (r (insert (f e) (f '' X)) = r (f '' X) ↔ GridClosure t X e)

/-- A simple restriction of rank at most two and size at least
`q+2` contains the excluded uniform matroid of rank two. -/
def Avoids (t q : ℕ) (r : Fn E) :=
  ∀ D : Set E,
    (∀ X, Simple (contractRank r D) X → contractRank r D X ≤ 2 → X.ncard ≤ q+1) ∧
    ¬ ∃ f, GridOn (contractRank r D) t f

def Class (t q : ℕ) (M : Rank E) :=
  Avoids t q M.rk ∧ Avoids t q (dualOn M.rk Set.univ)

/-- The nullity of a restriction is the number of complete strands
it contains, minus `ε` with truncation at zero. Equivalently, in the
dual each strand is a parallel class and the simplification is uniform
of rank `D.ncard - ε`. -/
def Homogeneous (r : Fn E) (D : Set (Set E)) :=
  (∀ C ∈ D, C.Nonempty) ∧ (∀ C ∈ D, ∀ B ∈ D, C ≠ B → Disjoint C B) ∧
  ∃ ε : ℕ, ε ≤ 1 ∧ ∀ X ⊆ ⋃₀ D, X.ncard - r X = {C ∈ D | C ⊆ X}.ncard - ε

def FullSeries (r : Fn E) (G C : Set E) :=
  C ⊆ G ∧ dualOn r G C = 1 ∧ (∀ e ∈ C, dualOn r G {e} = 1) ∧
  ∀ e ∈ G \ C, dualOn r G {e} = 1 → dualOn r G (insert e C) = 2

def ConnectedAt (r : Fn E) (S T : Set E) (h : ℕ) :=
  ∀ X, S ⊆ X → Disjoint T X → h ≤ cut r Set.univ X

def LinearSize (t q : ℕ) :=
  ∃ α : ℕ, 1 ≤ α ∧ ∀ {E : Type} [Fintype E] (M : Rank E),
    Class t q M → Simple M.rk Set.univ → Fintype.card E ≤ α*M.rk Set.univ

def Extraction (t q : ℕ) :=
  ∀ d : ℕ, 3 ≤ d → ∃ h : ℕ, ∀ {E : Type} [Fintype E] (M : Rank E),
    Class t q M → h ≤ Fintype.card E - M.rk Set.univ →
    ∃ D : Set (Set E), D.ncard = d ∧ Homogeneous M.rk D

def Linking (t q : ℕ) :=
  ∀ d : ℕ, 3 ≤ d → ∃ h : ℕ, ∀ {E : Type} [Fintype E] (M : Rank E) (S T : Set E),
    Class t q M → Disjoint S T → localConn M.rk S T = 0 → ConnectedAt M.rk S T h →
    ∃ J : Set E, Disjoint (S ∪ T) J ∧ M.rk J = J.ncard ∧
      localConn M.rk S J = 0 ∧ localConn M.rk T J = 0 ∧
      (∃ D : Set (Set E), D.ncard = d ∧ ⋃₀ D = J ∧ Homogeneous (contractRank M.rk (S ∪ T)) D) ∧
      d-1 ≤ localConn (contractRank M.rk J) S T

/-- The pruning conclusion makes no use of excluded minors. -/
def Pruning : Prop :=
  ∀ {E : Type} [Fintype E] (M : Rank E) (D : Set (Set E)) (k d : ℕ),
    Homogeneous M.rk D → cut M.rk Set.univ (⋃₀ D) ≤ k → 3 ≤ d → d+k ≤ D.ncard →
      ∃ B ⊆ D, B.ncard = d ∧ ∀ G : Set E, ⋃₀ B ⊆ G → G ⊆ (⋃₀ D)ᶜ ∪ ⋃₀ B →
        cut M.rk G (⋃₀ B) ≤ 1 ∧ ∀ C ∈ B, FullSeries M.rk G C ∧ cut M.rk G C ≤ 1

end Strand

def GridExclusions : Prop :=
  ∀ t q : ℕ, 1 ≤ t → 1 ≤ q → Strand.LinearSize t q ∧
    Strand.Extraction t q ∧ Strand.Linking t q ∧ Strand.Pruning

end GroupOptimization.GeneralDeltaIP.Paper.S3
