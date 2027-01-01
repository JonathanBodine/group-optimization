import GeneralDeltaChallenges.Paper3BlocksTest
import GeneralDeltaChallenges.TableCommon

/-!
# Lemma 3.18. Deterministic simultaneous decomposition

The algorithm uses field operations, equality tests, finite index
scans and tabulated arrays. Each display of a matrix or a family
indexed by a finite domain denotes its entry table. Dynamic programming
tables are filled once, and accesses to an already computed entry are
lookups. The costs charge the scans and elementary arithmetic of each
step in addition to the costs of recursive calls. Over the two-element
field scalar operations have constant bit cost. Table indices and
loop counters have polynomially bounded length.

The implementation neither receives nor computes a bound on witnesses.
The polynomial charged to it does not involve the rank allowance.
-/

noncomputable section

set_option autoImplicit false

namespace GroupOptimization.GeneralDeltaIP.Paper.S3.Test.Code

open scoped Classical

variable {I E K W J : Type}

open TableCluster

def keep [Field K] (M : Matrix I E K) (a : I → W) (b : E → W) :=
  Matrix.of fun i e ↦ if a i = b e then M i e else 0

def openEntry [Field K] (a : I → W) (b : E → W) (M : Matrix I E K)
    (U V : Finset W) (z : I × E) :=
  M z.1 z.2 ≠ 0 ∧ a z.1 ≠ b z.2 ∧ a z.1 ∉ V ∧ b z.2 ∉ U

variable [Field K] [Fintype I] [Fintype E]

/-- The scan, two label-set lookups and a rank-one update per
iteration. The lists of previously used pivot labels have length
at most the number of rows. -/
def pivotCharge (i e : ℕ) := 64*(1+i+e)^3

def eliminate (a : I → W) (b : E → W) (M : Matrix I E K)
    (U V : Finset W) : ℕ → Work (Matrix I E K)
  | 0 => ⟨M,0⟩
  | fuel+1 =>
    let charge := pivotCharge (Fintype.card I) (Fintype.card E)
    match first (openEntry a b M U V) with
    | none => ⟨keep M a b,charge⟩
    | some (i,e) =>
      let next := eliminate a b (sweep M i e) (insert (a i) U) (insert (b e) V) fuel
      ⟨next.out,charge + next.visits⟩

variable [Fintype J]

def applyTests (M : Matrix I E K) (p : I → E) (t : J → E → W) (X : Finset J) :
    ℕ → Work (Matrix I E K)
  | 0 => ⟨M,0⟩
  | fuel+1 =>
    let scan := 8*(1+Fintype.card J)
    match first (fun j ↦ j ∈ X) with
    | none => ⟨M,scan⟩
    | some j =>
      let prev := applyTests M p t (X.erase j) fuel
      let next := eliminate (fun i ↦ t j (p i)) (t j) prev.out ∅ ∅ (Fintype.card I+1)
      ⟨next.out,scan + next.visits + prev.visits⟩

def profile (Q : J → Set E) (e : E) := Finset.univ.filter fun j ↦ e ∈ Q j

def inputGroup (M : Matrix I E K) (Q : J → Set E) (X : Finset J) :=
  Matrix.of fun i e ↦ if profile Q e = X then M i e else 0

/-- Computing the realized profiles, grouping by comparison of their
test lists, forming the masked matrices and restoring the pivots. -/
def assemblyCharge (i e w j : ℕ) := 128*(1+i+e+w+j)^4

variable [Fintype W]

structure Output (I E W J K : Type) where
  discard : J → Set W
  tags : J → E → Option W
  matrix : Matrix I E K

def combine (M : Matrix I E K) (p : I → E) (P : Set E) (s : J → W → Set E)
    (D : J → Set W) (t : J → E → Option W) : Work (Matrix I E K) :=
  let Q j := checked P (s j) (D j)
  let profiles := Finset.univ.image (profile Q)
  let batch X := applyTests (inputGroup M Q X) p t X (Fintype.card J)
  let N := Matrix.of fun i e ↦ if e ∈ Set.range p then M i e else
    (batch (profile Q e)).out i e
  ⟨N,(∑ X ∈ profiles, (batch X).visits) +
    assemblyCharge (Fintype.card I) (Fintype.card E) (Fintype.card W) (Fintype.card J)⟩

def solve (M : Matrix I E K) (p : I → E) (P : Set E) (s : J → W → Set E)
    (L : J → Set W) : Work (Output I E W J K) :=
  let init j := process M p P (s j) (L j)
  let D j := (init j).out.discard
  let t j := (init j).out.tag
  let N := combine M p P s D t
  ⟨⟨D,t,N.out⟩,(∑ j, (init j).visits) + N.visits⟩

/-- A polynomial in the numbers of rows, columns, clusters and tests. -/
def visitBound (i e w j : ℕ) :=
  let gaussCost := (i+1)*(32*(1+i+e)^2)
  let pathCost := 16*(e+1)^2 + e*(32*(e+1)^3) + 32*(e+1)^2
  let testCost := (i+1)*(gaussCost + gaussCost + w*(e*pathCost) + scanCharge e w)
  let groupCost := j*(8*(1+j) + (i+1)*pivotCharge i e)
  j * testCost + (e * groupCost + assemblyCharge i e w j)

end GroupOptimization.GeneralDeltaIP.Paper.S3.Test.Code

namespace GroupOptimization.GeneralDeltaIP.Paper.S3

def PolynomialBlocks : Prop :=
  ∀ {K I E W J : Type} [Field K] [Fintype I] [Fintype E] [Fintype W] [Fintype J]
    (M : Matrix I E K) (p : I → E) (P : Set E) (s : J → W → Set E) (L : J → Set W),
    Test.Identity M p → Set.range p ⊆ P → (∀ j, TableCluster.Layout P (s j)) →
    let run := Test.Code.solve M p P s L
    run.visits ≤ Test.Code.visitBound (Fintype.card I) (Fintype.card E)
      (Fintype.card W) (Fintype.card J) ∧
    ∀ k, (∀ j, Test.Limit M P (s j) (L j) k) →
      Test.Decomposition M p P s L k run.out.discard run.out.tags run.out.matrix

end GroupOptimization.GeneralDeltaIP.Paper.S3
