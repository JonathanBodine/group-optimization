module

public import Challenges.DeltaModularIP.Systems

/-!
# Input and explicit output of Theorem B
-/

@[expose] public section

noncomputable section

namespace GroupOptimization.DeltaModularIP

open GroupSFM.Machine

variable {n r s : ℕ}

/-- Theorem B (Approximation by TU blocks coupled through a signed graph). The
error parameter for L and the supplied comparison matrix T. -/
def β (L : RationalSpace (Fin n)) (T : Matrix (Fin r) (Fin n) ℤ) : ℕ :=
  dist (bin L) (row₂ T) + Nat.log 2 (μ L)

/-- Theorem B (Approximation by TU blocks coupled through a signed graph), part (ii). The partition
is a bijection between the disjoint union of local coordinate sets and the original labels. Each
part has its own system and a bit selecting its kernel (true) or row space (false). -/
structure EdgeSum (n : ℕ) where
  count : ℕ
  size : Fin count → ℕ
  nonempty : ∀ i, 0 < size i
  coord : (Σ i, Fin (size i)) ≃ Fin n
  system : ∀ i, TUBlocks (size i)
  useKernel : Fin count → Bool

namespace EdgeSum

variable (F : EdgeSum n)

/-- Theorem B (Approximation by TU blocks coupled through a signed graph), part
(ii). Membership in a coordinate direct sum is independent membership of every
restriction in the specified factor space. -/
def Presents (R : RationalSpace (Fin n)) : Prop :=
  (∀ i, (F.system i).EdgeForm) ∧
  ∀ x, x ∈ R ↔ ∀ i, (fun j ↦ x (F.coord ⟨i, j⟩)) ∈ (F.system i).space (F.useKernel i)

/-- Theorem B (Approximation by TU blocks coupled through a signed graph), part
(iii). Pack cycles across the entire disjoint union of the link graphs. -/
def links := SignedGraph.disjointUnion fun i ↦ (F.system i).linkGraph

/-- Theorem B (Approximation by TU blocks coupled through a signed graph), part
(ii). For each factor return the original column numbers in local order, the
choice of space, and the complete edge-form system. -/
def output : Value :=
  .vec F.count fun i ↦
    .pair (.vec (F.size i) fun j ↦ .idx (F.coord ⟨i, j⟩).val)
      (.pair (.bit (F.useKernel i)) (F.system i).input)

end EdgeSum

/-- Theorem B (Approximation by TU blocks coupled through a signed graph), parts
(i)–(iii) and Corollary 3.2 (Spaces of bounded μ near TU blocks coupled through a
signed graph). The explicit factors describe R. The spectrum consists of nonzero
magnitudes, so the exponent may start at zero. -/
def Approximation (L : RationalSpace (Fin n)) (K : ℕ) (out : Value) : Prop :=
  ∃ (R : RationalSpace (Fin n)) (F : EdgeSum n),
    dist L R ≤ K^2 ∧ (∀ a ∈ spectrum R, ∃ j ≤ K, a = 2^j) ∧ μ R ≤ 2^K ∧
    F.Presents R ∧ F.links.PackingAtMost K ∧ out = F.output

/-- Theorem B (Approximation by TU blocks coupled through a signed graph). Supply just the
integral basis Φ and the TU comparison T, with the common column ground set of T and row ground
set of Φ numbered by Fin n. -/
def comparisonInput (Φ : Matrix (Fin n) (Fin s) ℤ) (T : Matrix (Fin r) (Fin n) ℤ) :
    Value := .pair (.integerMatrix Φ) (.integerMatrix T)

/-- Theorem B (Approximation by TU blocks coupled through a signed graph) and Corollary 3.2
(Spaces of bounded μ near TU blocks coupled through a signed graph). One absolute constant
controls both constructions. The first program is uniform at unbounded μ. For fixed D a strongly
polynomial program may depend on D. Neither receives β or a certificate of the promises. -/
def ApproximationBound (cB : ℕ) : Prop :=
  (∃ (q : Program) (d e : ℕ), ∀ {n r s : ℕ} (L : RationalSpace (Fin n))
    (Φ : Matrix (Fin n) (Fin s) ℤ) (T : Matrix (Fin r) (Fin n) ℤ),
    IntegralBasis Φ L → TU T →
    BitRun q d e (n + r + s) (comparisonInput Φ T) (Approximation L (cB * β L T))) ∧
  ∀ D : ℕ, 1 ≤ D → ∃ (q : Program) (d e : ℕ), ∀ {n r s : ℕ} (L : RationalSpace (Fin n))
    (Φ : Matrix (Fin n) (Fin s) ℤ) (T : Matrix (Fin r) (Fin n) ℤ),
    IntegralBasis Φ L → TU T → μ L ≤ D →
    StrongRun q d e (n + r + s) (comparisonInput Φ T) (Approximation L (cB * β L T))

/-- Definition 10.2. The defect pays the symmetric distance and twice the
integer logarithm of the maximal-minor ratio. An exact pair has defect zero. -/
def defect {E : Type} [Fintype E] (L : RationalSpace E) (V : BinarySpace E) : ℕ :=
  dsym (bin L) V + 2 * Nat.log 2 (μ L)

/-- Corollary 1.4. The prepared slice data repeat terminal flags for direct access. Their storage
is charged. Theorem B (Approximation by TU blocks coupled through a signed graph), Corollary 3.2
(Spaces of bounded μ near TU blocks coupled through a signed graph) and Lemma 3.3 use `output`
alone. -/
def EdgeSum.markedOutput (F : EdgeSum n) : Value :=
  .pair (.vec F.count fun i ↦ (F.system i).terminalMask) F.output

end GroupOptimization.DeltaModularIP
