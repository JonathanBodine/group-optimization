import GroupOptimization.Statements.SignedSums
import GroupOptimization.Statements.TriangleSums

/-! # Lemma 2.9, unsplitting and signed TU factorization

The input to the algorithms is the matrix and the indicated shore. The
represented matroid and the virtual family are mathematical promises. We
use the IntegerTape model of the preceding papers and separately bound
the number of numerical operations and the full bit-level computation.
-/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Paper.S2

open Matrix BinaryMatroids SignedSums
open scoped Classical

namespace Greedy

variable {α : Type}

/-- Transfer exactly one minority element of a split virtual triangle. -/
def Move (S : Set (Set α)) (p q : Set α × Set α) : Prop :=
  ∃ T ∈ S, T.ncard = 3 ∧ ∃ e ∈ T,
    (e ∈ p.2 ∧ T \ {e} ⊆ p.1 ∧ q = (insert e p.1,p.2 \ {e})) ∨
    (e ∈ p.1 ∧ T \ {e} ⊆ p.2 ∧ q = (p.1 \ {e},insert e p.2))

def remaining (S : Set (Set α)) (p : Set α × Set α) : Set (Set α) :=
  {T ∈ S | T.ncard = 3 ∧ ¬ T ⊆ p.1 ∧ ¬ T ⊆ p.2}

def Unsplitting : Prop :=
  ∀ {α : Type} [Fintype α] (M : Matroid α) (S : Set (Set α)),
    TriangleSums.IsVirtualSeparatorFamily M S →
    (∀ X, IsSeparation 1 M X → TriangleSums.Unsplit M S X) ∧
    (KConnected 2 M → ∀ X, IsExactSeparation 2 M X →
      2 ≤ rank M X → 2 ≤ rank M (M.E \ X) →
      let reach := Relation.ReflTransGen (Move S) (X,M.E \ X)
      (∃ p, reach p ∧ TriangleSums.Unsplit M S p.1) ∧
      ∀ p, reach p →
        p.2 = M.E \ p.1 ∧ IsExactSeparation 2 M p.1 ∧
        rank M p.1 = rank M X ∧ rank M p.2 = rank M (M.E \ X) ∧
        2 ≤ p.1.ncard ∧ 2 ≤ p.2.ncard ∧
        (TriangleSums.Unsplit M S p.1 ↔ ¬ ∃ q, Move S p q) ∧
        ∀ q, Move S p q → (remaining S q).ncard < (remaining S p).ncard)

end Greedy

variable {r m s : ℕ}

/-- Old labels in increasing order, then the ordered new columns. -/
def factorEntries {X : Finset (Fin m)} (F : Factor X s) : List ℚ :=
  (List.ofFn fun i : Fin F.rows ↦
    (List.ofFn fun j : Fin X.card ↦ (F.matrix i (.inl (X.orderIsoOfFin rfl j)) : ℚ)) ++
    List.ofFn (fun j ↦ (F.matrix i (.inr j) : ℚ))).flatten

/-- Every numerical tape entry is ternary at every execution prefix. -/
def TernaryMatrixTape (prog : IntegerTape.Program) (start : IntegerTape.Store)
    (t : IntegerTape.Trace) : Prop :=
  ∀ n ≤ t.length, ∀ k u, IntegerTape.Reach none IntegerTape.noCalls
      [some prog] start (t.take n) k u →
    ∀ tape j, let q := (u.rat tape).cell j
              q.den = 1 ∧ Polyhedra.Ternary q.num

/-- In addition to polynomial total running time and ternary numerical
storage, the trace pays at most C r m² field operations, comparisons
and integer divisions. Both explicit matrices are emitted, with row
counts separated by a false bit, and are left on the numerical tape. -/
def ComputesFactors {s : ℕ} (prog : IntegerTape.Program) (C d : ℕ)
    (A : Matrix (Fin r) (Fin m) ℤ) (X : Finset (Fin m))
    (post : Factor X s → Factor Xᶜ s → Prop) : Prop :=
  let start := input A X
  let poly := C * (r + m + 1) ^ d
  ∃ (t : IntegerTape.Trace) (z : IntegerTape.Store) (L : Factor X s) (R : Factor Xᶜ s),
    let entries := factorEntries L ++ factorEntries R
    IntegerTape.Executes prog start t z ∧ IntegerTape.Within start t poly poly ∧
    t.countP isArithmetic ≤ C * r * m ^ 2 ∧ TernaryMatrixTape prog start t ∧
    z.result = (List.replicate L.rows true ++ [false] ++ List.replicate R.rows true, entries) ∧
    (∀ i : Fin entries.length, (z.rat 0).cell i.val = entries[i]) ∧
    FullRowRankTU L.matrix ∧ FullRowRankTU R.matrix ∧ post L R

/-- Both full-row-rank TU factorizations, including labelled binary sums
and the exact integer trace conditions. In part (2) the cut need not be
unsplit. -/
def SignedFactors : Prop :=
  ∃ (two three : IntegerTape.Program) (C d : ℕ),
    IntegerTape.OracleFree two ∧ IntegerTape.OracleFree three ∧
    ∀ (r m : ℕ) (A : Matrix (Fin r) (Fin m) ℤ) (M : Matroid (Fin m)) (X : Finset (Fin m)),
      FullRowRankTU A → RepresentsAll A M →
      (TwoSeparation M X → ComputesFactors (s := 1) two C d A X fun L R ↦
        LabelledSum 2 M L R ∧ KernelGluing A L R (fun a b ↦ a 0 + b 0 = 0)) ∧
      (∀ S, VirtualSeparators M S → ThreeSeparation M S X →
        ComputesFactors (s := 3) three C d A X fun L R ↦
          LabelledSum 3 M L R ∧ PositiveTriangle L ∧ PositiveTriangle R ∧
          KernelGluing A L R (fun a b ↦ ∃ z : ℤ, ∀ j, a j + b j = z))

def UnsplittingAndFactors : Prop := Greedy.Unsplitting ∧ SignedFactors

end GroupOptimization.GeneralDeltaIP.Paper.S2
