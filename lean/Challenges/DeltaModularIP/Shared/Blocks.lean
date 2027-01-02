module

public import Challenges.DeltaModularIP.Systems
public import Challenges.GroupConstrainedIP.GraphData

/-!
# Terminal systems, block charts and graphic hosts
-/

@[expose] public section

noncomputable section

namespace GroupOptimization.DeltaModularIP.SignedCycles

open Matrix
open scoped Classical

variable {V E I G : Type} {n m r v : ℕ}

/-- Section 11.1. Unlike Definition 3.1 (TU blocks coupled through a signed graph), a block may
omit the ground. -/
def System (S : TUBlocks n) : Prop :=
  S.BlockDiagonal ∧ (∀ j, ∃ i, j ∈ S.part i) ∧ S.TerminalCondition

/-- Lemma 11.1 (Terminal differences in connected blocks) and Theorem 11.3 (Three terminals and
the minor set). Column j of Q is the successive difference of terminals j and j + 1, starting with
a₀, which may be nonzero. -/
def differences {R : Type} [Sub R] (a : Fin (r + 1) → V → R) : Matrix V (Fin r) R :=
  Matrix.of fun u j ↦ a j.castSucc u - a j.succ u

/-- Theorem 11.3(i) (Three terminals and the minor set). Data of one block on E. For rank zero, a
single zero placeholder pads the empty list and the zero kernel trace. -/
structure BlockChart (v : ℕ) (E : Type) where
  p : ℕ
  T : Matrix (Fin p) E ℤ
  basis : Fin p ↪ E
  r : ℕ
  a : Fin (r + 1) → Fin v → ℤ
  A : Matrix (Fin r) E ℤ

namespace BlockChart

variable (B : BlockChart v E)

/-- Theorem 11.3(i) (Three terminals and the minor set). The list has two or three distinct
entries or is empty, and stacking A below the private matrix gives independent rows. -/
def Valid (Λ : TerminalList v) (P : Matrix (Fin v) E ℤ) : Prop :=
  B.r ≤ 2 ∧ (if B.r = 0 then Λ.entries = ∅ ∧ B.a = 0
    else Function.Injective B.a ∧ Set.range B.a = Λ.entries) ∧
  B.T.submatrix id B.basis = 1 ∧ B.A.submatrix id B.basis = 0 ∧
  P = differences B.a * B.A ∧ LinearIndependent ℚ (overQ (B.T.fromRows B.A)).row

/-- Theorem 11.3(ii) (Three terminals and the minor set). The coefficients of the successive
differences give (ζ,−ζ) or (ζ₁,ζ₂−ζ₁,−ζ₂) on the terminals. -/
def kernelTrace [Fintype E] (x : E → ℚ) : Fin (B.r + 1) → ℚ :=
  let ζ := overQ B.A *ᵥ x
  Fin.snoc ζ 0 - Fin.cons 0 ζ

/-- Theorem 11.3(ii) (Three terminals and the minor set). Add the terminal contributions of one
block. -/
def contribution [Fintype E] (x : E → ℚ) : Fin v → ℚ :=
  ∑ j, B.kernelTrace x j • (fun u ↦ (B.a j u : ℚ))

/-- Theorem 11.3(ii) (Three terminals and the minor set). Rank two adds the cyclic closing
difference to θ. In ranks zero and one the trace is θ itself. -/
def rowTrace (θ : Fin B.r → ℚ) : Fin (if B.r = 2 then 3 else B.r) → ℚ :=
  fun i ↦ if h : i.val < B.r then θ ⟨i.val, h⟩ else -∑ j, θ j

/-- Theorem 11.3(ii) (Three terminals and the minor set). Private potentials and the coefficients
of the A rows. -/
def RowAt (x : E → ℚ) (θ : Fin B.r → ℚ) : Prop :=
  ∃ ϱ, x = (overQ B.T)ᵀ *ᵥ ϱ + (overQ B.A)ᵀ *ᵥ θ

end BlockChart

end GroupOptimization.DeltaModularIP.SignedCycles

namespace GroupOptimization.DeltaModularIP.GraphicHost

open Matrix Module GroupSFM.Machine
open scoped Classical

variable {p n d h : ℕ}

/-- Appendix F, notation. Parallel vectors are nonzero rational multiples of one another. -/
def Parallel {I : Type} (x y : I → ℚ) : Prop :=
  x ≠ 0 ∧ y ≠ 0 ∧ ∃ a : ℚ, x = a • y

/-- Appendix F, notation. The trace space ℚᵐ₀ consists of vectors of sum zero. -/
def zeroSum (m : ℕ) : RationalSpace (Fin m) where
  carrier := {ξ | ∑ j, ξ j = 0}
  zero_mem' := by simp
  add_mem' := by
    intro x y hx hy
    change ∑ j, x j = 0 at hx
    change ∑ j, y j = 0 at hy
    simp [Pi.add_apply, Finset.sum_add_distrib, hx, hy]
  smul_mem' := by
    intro a x hx
    change ∑ j, x j = 0 at hx
    simp [Pi.smul_apply, ← Finset.mul_sum, hx]

/-- Appendix F, notation and Definition F.2(b). The trace eⱼ − eₖ in ℚᵐ₀. -/
def difference {m : ℕ} (j k : Fin m) : zeroSum m :=
  ⟨Pi.single j 1 - Pi.single k 1, by
    change ∑ i, ((Pi.single j 1 - Pi.single k 1 : Fin m → ℚ) i) = 0
    simp [Pi.sub_apply, Finset.sum_sub_distrib, Pi.single_apply]⟩

/-- Lemma F.1 (Properties of TU matrices) (i). Selecting one column for each row gives the
identity. -/
def UnitColumns {I J R : Type} [Zero R] [One R] [DecidableEq I] (M : Matrix I J R) : Prop :=
  ∃ B : I → J, M.submatrix id B = 1

/-- Lemma F.1 (Properties of TU matrices) (ii). For independent rows a column basis is an ordered
nonsingular minor on all rows. Nonsingularity also rules out repeated columns. -/
def ColumnBasis (M : Matrix (Fin p) (Fin n) ℤ) (B : Fin p → Fin n) : Prop :=
  (M.submatrix id B).det ≠ 0

/-- Lemma F.1 (Properties of TU matrices) (ii). The normalized dependence at f is a ternary
circuit. It is unique with this normalization and gives all circuits supported in B ∪ {f} up to
sign. -/
def FundamentalCircuit (M : Matrix (Fin p) (Fin n) ℤ) (B : Fin p → Fin n) (f : Fin n) : Prop :=
  let S := insert f (Set.range B)
  ∃ z : Fin n → ℤ, Circuit (kernel M) z ∧ z f = 1 ∧ Function.support z ⊆ S ∧
    (∀ j, z j ∈ Set.range SignType.cast) ∧
    (∀ x ∈ kernel M, x f = 1 → Function.support x ⊆ S → x = fun j ↦ (z j : ℚ)) ∧
    ∀ y, Circuit (kernel M) y → Function.support y ⊆ S → y = z ∨ y = -z

/-- Lemma F.1 (Properties of TU matrices) (iii). A column has at most one 1 and one −1 and is zero
elsewhere. Row 0 of the extended index set stands for an absent entry of either sign. -/
def IncidenceColumn (x : Fin p → ℤ) : Prop :=
  ∃ u v : Fin (p + 1), ∀ i : Fin p,
    x i = (if u = i.succ then 1 else 0) - (if v = i.succ then 1 else 0)

/-- Lemma F.1 (Properties of TU matrices) (iv) and Definition F.2(c). A three-element circuit of
the column matroid is a minimally dependent triple. -/
def Triangle (M : Matrix (Fin p) (Fin n) ℤ) (T : Finset (Fin n)) : Prop :=
  T.card = 3 ∧ ¬ LinearIndepOn ℚ (overQ M).col (T : Set (Fin n)) ∧
    ∀ S : Set (Fin n), S ⊂ (T : Set (Fin n)) → LinearIndepOn ℚ (overQ M).col S

/-- Appendix F.2. The chosen block of a system as in Lemma 11.2 (Graphic host reduction). No list
is grounded and the chosen block has at least four terminals. -/
structure Block where
  n : ℕ
  S : TUBlocks n
  i : Fin S.t
  diagonal : S.BlockDiagonal
  cover : ∀ e, ∃ j, e ∈ S.part j
  ungrounded : ∀ j, (S.Λ j).grounded = false
  terminals : S.TerminalCondition
  many : 4 ≤ (S.Λ i).arity

namespace Block

variable (b : Block)

/-- Appendix F.2. Number of columns of the selected block. -/
abbrev size := (b.S.part b.i).card

/-- Appendix F.2. Number m of distinct signed terminals. -/
abbrev m := (b.S.Λ b.i).arity

/-- Appendix F.2. Private matrix Mᵢ with Eᵢ in increasing order. Other blocks' rows
are zero on Eᵢ and affect neither rank nor kernel. -/
def M := b.S.M.submatrix id ((b.S.part b.i).orderEmbOfFin rfl)

/-- Appendix F.2. Coupling Pᵢ in the same column order. -/
def P := b.S.P.submatrix id ((b.S.part b.i).orderEmbOfFin rfl)

/-- Equation (F.1). Enumerate εⱼ eᵥⱼ by increasing vertex, using the listed sign. -/
def terminal (j : Fin b.m) : Fin b.S.v → ℚ :=
  let Λ := b.S.Λ b.i
  let V := Finset.univ.filter fun u ↦ (Λ.sign u).isSome
  let v : V := V.orderIsoOfFin rfl j
  let ε := (Λ.sign v.val).get (Finset.mem_filter.mp v.property).2
  fun u ↦ (signedUnit v.val ε u : ℚ)

/-- Equation (F.1). The pairs (x, ξ) allowed by Mᵢ and the coupling rows Pᵢ. -/
def allowedPairs : Set ((Fin b.size → ℚ) × ↥(zeroSum b.m)) :=
  {p | p.1 ∈ kernel b.M ∧ overQ b.P *ᵥ p.1 = ∑ j, p.2.val j • b.terminal j}

end Block

end GroupOptimization.DeltaModularIP.GraphicHost
