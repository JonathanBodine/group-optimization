import GeneralDeltaChallenges.TableCluster

/-!
# Lemma 3.18. Simultaneous block decomposition

A mark belongs to at most one cluster per test. Empty clusters allow
different cluster sets to use a single ambient label type.
-/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Paper.S3

open scoped Classical

namespace Test

variable {K I E : Type} [Field K]

def cols (M : Matrix I E K) (X : Set E) :=
  Submodule.span K (M.col '' X)

def Identity (M : Matrix I E K) (p : I → E) :=
  ∀ i, M.col (p i) = Pi.single i 1

/-- The two lists share precisely the physical part of their bases.
Cardinality and spanning give the two basis tests. -/
structure Witness [Fintype I] (M : Matrix I E K) (P S T : Set E)
    (m : ℕ) (H : Set E) : Prop where
  inside : H ⊆ P
  a : S.ncard = m
  b : T.ncard = m
  size : H.ncard + m = Fintype.card I
  first : cols M (H ∪ S) = ⊤
  second : cols M (H ∪ T) = ⊤

def Limit [Fintype I] {W : Type} (M : Matrix I E K) (P : Set E)
    (s : W → Set E) (L : Set W) (k : ℕ) :=
  ∀ S T m H, TableCluster.Allowed s L S T → Witness M P S T m H → m ≤ k

def cost (k : ℕ) : ℕ → ℕ
  | 0 => 0
  | j+1 =>
    let h := cost k j
    let q := 2*k + h
    h + q + 4*q^2

def desired {W : Type} (L : Set W) (i : W) := if i ∈ L then some i else none

/-- `none` labels the residual block. The tag on an identity column
is the label of the corresponding row. -/
def Decomposition [Fintype E] [Fintype I] {W J : Type} [Fintype J]
    (M : Matrix I E K) (p : I → E) (P : Set E) (s : J → W → Set E)
    (L : J → Set W) (k : ℕ) (D : J → Set W) (t : J → E → Option W)
    (N : Matrix I E K) : Prop :=
  Identity N p ∧
  (M - N).rank ≤ 2^(Fintype.card J) * cost k (Fintype.card J) ∧
  (∀ j, (D j).ncard ≤ 2*k) ∧
  (∀ j i, ∀ e ∈ P, t j (p i) ≠ t j e → N i e = 0) ∧
  ∀ j c, c ∉ D j → ∀ e ∈ s j c, t j e = desired (L j) c ∧
    ∀ i, t j (p i) ≠ t j e → N i e = 0

end Test

def SimultaneousBlocks : Prop :=
  ∀ {K I E W J : Type} [Field K] [Fintype I] [Fintype E] [Fintype W] [Fintype J]
    (M : Matrix I E K) (p : I → E) (P : Set E) (s : J → W → Set E) (L : J → Set W),
    Test.Identity M p → Set.range p ⊆ P → (∀ j, TableCluster.Layout P (s j)) →
      ∃ D t N, ∀ k, (∀ j, Test.Limit M P (s j) (L j) k) →
        Test.Decomposition M p P s L k D t N

end GroupOptimization.GeneralDeltaIP.Paper.S3
