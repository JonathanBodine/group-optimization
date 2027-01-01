import GeneralDeltaChallenges.Paper3Prediction
import GeneralDeltaChallenges.SwitchSeparated
import GeneralDeltaChallenges.TrackMobile
import GeneralDeltaChallenges.PerimeterReady

/-!
# Lemma 3.17. Separated square-grid readings over arbitrary fields
-/

noncomputable section

set_option autoImplicit false

namespace GroupOptimization.GeneralDeltaIP.Paper.S3

namespace Sparse

open Binary Function Matrix Replication
open Module (finrank)
open scoped Classical

variable {K E V I J W M F : Type} [Field K] {m n p q k c r t s L h : ℕ}

abbrev Code (K E : Type) [Field K] := Submodule K (E → K)

def orient (K : Type) [Field K] (s : E → Bool) : (E → K) →ₗ[K] (E → K) where
  toFun x e := if s e then -x e else x e
  map_add' x y := by ext e; by_cases h : s e <;> simp [h]; abel
  map_smul' a x := by ext e; by_cases h : s e <;> simp [h]

def turn (s : E → Bool) (U : Code K E) := U.map (orient K s)

/-- All orientations of the complete graph. -/
def full (K : Type) [Field K] (p : ℕ) : Code K (Clique.Edge p) :=
  Subdivision.tension K (fun e ↦ e.val.1) (fun e ↦ e.val.2)

def sMinor (U : Code K E) (X : Code K I) := ∃ s, HasMinor U (turn s X)

def readings [Fintype V] (A : I → V → K) : (V → K) →ₗ[K] (I → K) :=
  LinearMap.pi fun i ↦ (dotProductBilin K K) (A i)

def system [Fintype V] (a b : E → V) (A : I → V → K) : Code K (E ⊕ I) :=
  LinearMap.range ({
    toFun := fun x ↦ Sum.elim (Subdivision.diff K a b x) (readings A x)
    map_add' := by intro x y; ext (i|i) <;> simp
    map_smul' := by intro c x; ext (i|i) <;> simp
  } : (V → K) →ₗ[K] ((E ⊕ I) → K))

/-- Only nonzero ratios are required here. The proof enlarges the
alphabet explicitly to include zero. -/
def Palette (U : Code K E) (C : Finset K) : Prop :=
  ∀ {I : Type} [Fintype I] (X : Code K I), HasMinor U X → finrank K X = 1 →
    ∀ x ∈ X, ∀ i j, x i ≠ 0 → x j ≠ 0 →
      x i / x j ∈ C ∧ -(x i / x j) ∈ C

def separated (L : ℕ) (S : Set (Grid.Vertex n)) :=
  ∀ x ∈ S, ∀ y ∈ S, x ≠ y →
    x.1.val + L ≤ y.1.val ∨ y.1.val + L ≤ x.1.val ∨
    x.2.val + L ≤ y.2.val ∨ y.2.val + L ≤ x.2.val

def deep (L : ℕ) (x : Grid.Vertex n) :=
  L ≤ x.1.val ∧ x.1.val + L ≤ n ∧ L ≤ x.2.val ∧ x.2.val + L ≤ n

def Repair [Fintype I] [Fintype V] (A : Matrix I V K) (S : Set V) (k : ℕ) :=
  ∃ D : Matrix I S K, D.rank ≤ k ∧
    ∀ i, (support ((A.submatrix id Subtype.val + D).row i)).ncard ≤ 1

def Clear (A : Matrix I V K) (S : Set V) (k : ℕ) :=
  ∃ B ⊆ S, B.ncard ≤ k ∧ ∀ i, {v ∈ S \ B | A i v ≠ 0}.ncard ≤ 1

def Separate [Fintype I] [Fintype V] (A : Matrix I V K) (S T : Set V) (k : ℕ) :=
  ∃ D : Matrix I V K, D.rank ≤ k ∧
    ∀ i, (∀ v ∈ S, (A+D) i v = 0) ∨ (∀ v ∈ T, (A+D) i v = 0)

/-- The Lean grid parameter counts unit steps, hence its side has n+1
vertices. S and T are a bipartition of their union. The grid orientation
is arbitrary. -/
def SeparatedReadings : Prop :=
  ∀ p b c : ℕ, 5 ≤ p → 2 ≤ c → ∃ L k : ℕ, 1 ≤ L ∧ 1 ≤ k ∧
    ∀ {K I : Type} [Field K] [Fintype I] {n : ℕ} (A : Matrix I (Grid.Vertex n) K)
      (s : Grid.Edge n → Bool), (∀ i, ∑ v, A i v = 0) →
      let X := turn (Sum.elim s (fun _ ↦ false)) (system Interior.left Interior.right A.row)
      (∃ C : Finset K, C.card ≤ c ∧ Palette X C) →
      (∃ Y, distance X Y ≤ b ∧ ¬ sMinor Y (full K p)) →
      (∀ S, separated L S → (∀ x ∈ S, deep L x) →
        Repair A S k ∧ (CharZero K → Clear A S k)) ∧
      (∀ S T, Disjoint S T → separated L (S ∪ T) → (∀ x ∈ S, deep L x) →
        Separate A S T k)

end Sparse

end GroupOptimization.GeneralDeltaIP.Paper.S3
