import Challenges.DeltaModularIP.Shared.RootInequalities
import Challenges.DeltaModularIP.Shared.Slices
import GroupOptimization.DeltaModularIP.StableSetsSplittingAndBoxOptimization
import GroupOptimization.DeltaModularIP.StableSetsAndBoxOptimization.PackingAndRounding

/-!
# Stable sets, potentials, splitting and box optimization (Corollary 1.4 and Sections 15–18)

Indices in algorithm inputs run from zero. Lists of solutions are explicit vectors.
A bound on a list is uniform in all the label queries it serves. In particular, a
listing program sees neither the group nor the query.
-/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.integerPointsInWidePolytopes_aux_Proof

open Gain Matrix

def flatConstant (r : ℕ) : ℝ := ((4 : ℝ)^r - 1) / 3

def RationalPoints {r : ℕ} (S : Set (Fin r → ℝ)) : Prop :=
  ∀ x ∈ S, ∀ j, ∃ q : ℚ, (q : ℝ) = x j

def ElementaryFlat : Prop :=
  ∀ (r : ℕ) (S : Set (Fin r → ℝ)), S.Finite → S.Nonempty → RationalPoints S →
    Wide S (flatConstant r) → ∃ z : Fin r → ℤ, realGain z ∈ convexHull ℝ S

end GroupOptimization.DeltaModularIP.Shared.integerPointsInWidePolytopes_aux_Proof

namespace GroupOptimization.DeltaModularIP.Shared.splittingFromLongestPartitions_aux_Proof

open Matrix Finset

variable {N m r : ℕ}

def Agrees (x y : Fin N → ℤ) : Prop :=
  ∀ j, (0 ≤ x j → 0 ≤ y j) ∧ (x j ≤ 0 → y j ≤ 0)

def Conformal (x y : Fin N → ℤ) : Prop :=
  ∀ j, min 0 (x j) ≤ y j ∧ y j ≤ max 0 (x j)

structure Parts (Y : Submodule ℤ (Fin N → ℤ)) (x : Fin N → ℤ)
    (f : Fin m → Fin N → ℤ) : Prop where
  mem : ∀ i, f i ∈ Y
  nz : ∀ i, f i ≠ 0
  signs : ∀ i, Agrees x (f i)
  total : ∑ i, f i = x

structure Longest (Y : Submodule ℤ (Fin N → ℤ)) (x : Fin N → ℤ)
    (f : Fin m → Fin N → ℤ) : Prop extends Parts Y x f where
  maximal : ∀ {k : ℕ} (g : Fin k → Fin N → ℤ), Parts Y x g → k ≤ m

def SignedBox (f : Fin m → Fin N → ℤ) (A : Finset (Fin m))
    (s : Fin m → ℤ) (y : Fin N → ℤ) : Prop :=
  ∀ j, (∑ i ∈ A, min 0 (s i * f i j)) ≤ y j ∧ y j ≤ ∑ i ∈ A, max 0 (s i * f i j)

def ratGain (p : Fin r → ℤ) : Fin r → ℚ := fun i => (p i : ℚ)

variable (Y : Submodule ℤ (Fin N → ℤ)) (W : Matrix (Fin r) (Fin N) ℤ)

def LongestTest (ε : ℝ) (L : ℕ) : Prop :=
  ∀ (x : Fin N → ℤ), x ∈ Y → ∀ {m : ℕ} (f : Fin m → Fin N → ℤ), Longest Y x f →
    ∀ (A : Finset (Fin m)) (s : Fin m → ℤ) (u : Fin m → ℚ) (p : Fin r → ℤ),
      LinearIndependent ℚ (fun i : A => ratGain (W *ᵥ f i.val)) →
      (∀ i ∈ A, |s i| = 1) → (∀ i ∈ A, 0 ≤ u i) → ((∑ i ∈ A, u i : ℚ) : ℝ) ≤ ε →
      (∑ i ∈ A, (u i * (s i : ℚ)) • ratGain (W *ᵥ f i)) = (L : ℚ) • ratGain p →
      ∃ z ∈ Y, W *ᵥ z = (L : ℤ) • p ∧ SignedBox f A s z

def LatticeSplits (B : ℕ) : Prop :=
  ∀ x ∈ Y, ∀ p q : Fin r → ℤ, ∀ n : ℕ, 0 < n → q ⬝ᵥ p = 1 → W *ᵥ x = (n : ℤ) • p →
    ∃ (m : ℕ) (f : Fin m → Fin N → ℤ), Parts Y x f ∧
      ∀ i, ∃ j : ℕ, 0 < j ∧ j ≤ B ∧ W *ᵥ f i = (j : ℤ) • p

def ZeroGraver (x : Fin N → ℤ) : Prop :=
  x ∈ Y ∧ W *ᵥ x = 0 ∧ x ≠ 0 ∧
    ∀ y ∈ Y, W *ᵥ y = 0 → Conformal x y → y = 0 ∨ y = x

def GraverLength (B : ℕ) : Prop :=
  ∀ (x : Fin N → ℤ), ZeroGraver Y W x →
    ∀ {m : ℕ} (f : Fin m → Fin N → ℤ), Parts Y x f → m ≤ (2 * B * B.factorial)^r

def LongestSplitting : Prop :=
  ∀ (r L : ℕ) (ε : ℝ), 0 < r → 0 < L → 0 < ε → ε ≤ 1 →
    ∃ B : ℕ, 0 < B ∧ ∀ {N : ℕ} (Y : Submodule ℤ (Fin N → ℤ))
      (W : Matrix (Fin r) (Fin N) ℤ), LongestTest Y W ε L →
      LatticeSplits Y W B ∧ GraverLength Y W B

end GroupOptimization.DeltaModularIP.Shared.splittingFromLongestPartitions_aux_Proof

namespace GroupOptimization.DeltaModularIP.Shared.splittingFromLongestPartitions_aux_Proof

open Matrix Finset Gain
open private conformal_sum from GroupOptimization.DeltaModularIP.Shared.Gain.FiberCode
open private inherit_sign from GroupOptimization.DeltaModularIP.Shared.Gain.PanelRead

variable {N m r B : ℕ} {Y : Submodule ℤ (Fin N → ℤ)}
  {W : Matrix (Fin r) (Fin N) ℤ} {x : Fin N → ℤ} {f : Fin m → Fin N → ℤ}

theorem Parts.splittingFromLongestPartitions_aux_subsum (hf : Parts Y x f) (A : Finset (Fin m)) :
    Conformal x (∑ i ∈ A, f i) :=
  conformal_sum hf.total hf.signs A

theorem splittingFromLongestPartitions_aux_single_part (hx : x ∈ Y) (hne : x ≠ 0) : Parts Y x (fun _ : Fin 1 => x) :=
  ⟨fun _ => hx, fun _ => hne, fun _ _ => ⟨id,id⟩, by simp⟩

def LatticeCuts (Y : Submodule ℤ (Fin N → ℤ)) (W : Matrix (Fin r) (Fin N) ℤ) (B : ℕ) : Prop :=
  ∀ x ∈ Y, ∀ p q : Fin r → ℤ, ∀ n : ℕ, q ⬝ᵥ p = 1 → W *ᵥ x = (n : ℤ) • p → B < n →
    ∃ (v : Fin N → ℤ) (j : ℕ), 0 < j ∧ j < n ∧ v ∈ Y ∧
      W *ᵥ v = (j : ℤ) • p ∧ Conformal x v

theorem splittingFromLongestPartitions_aux_gain_ne {n : ℕ} {p q : Fin r → ℤ} (hn : 0 < n) (hp : q ⬝ᵥ p = 1)
    (hw : W *ᵥ x = (n : ℤ) • p) : x ≠ 0 := by
  intro he
  have e := congrArg (fun y => q ⬝ᵥ y) hw
  simp only [he, mulVec_zero, dotProduct_zero, dotProduct_smul, hp, smul_eq_mul, mul_one] at e
  omega

theorem LatticeCuts.splittingFromLongestPartitions_aux_splits (cut : LatticeCuts Y W B) : LatticeSplits Y W B := by
  intro x hx p q n hn hp gain
  induction n using Nat.strong_induction_on generalizing x with
  | ind n ih =>
    rcases le_or_gt n B with small|large
    · exact ⟨1,_,splittingFromLongestPartitions_aux_single_part hx (splittingFromLongestPartitions_aux_gain_ne hn hp gain), fun _ => ⟨n,hn,small,gain⟩⟩
    obtain ⟨a,j,hj,hjn,ha,ga,box⟩ := cut x hx p q n hp gain large
    have hg : W *ᵥ (x-a) = ((n-j : ℕ) : ℤ) • p := by
      rw [mulVec_sub,gain,ga,Nat.cast_sub hjn.le,sub_smul]
    obtain ⟨k,v,hv,vok⟩ := ih j hjn a ha hj ga
    obtain ⟨l,y,hy,yok⟩ := ih (n-j) (by omega) (x-a) (Y.sub_mem hx ha) (by omega) hg
    refine ⟨k+l,Fin.append v y,⟨?_,?_,?_,?_⟩,?_⟩
    · intro i
      cases i using Fin.addCases <;> simp only [Fin.append_left,Fin.append_right]
      · exact hv.mem _
      · exact hy.mem _
    · intro i
      cases i using Fin.addCases <;> simp only [Fin.append_left,Fin.append_right]
      · exact hv.nz _
      · exact hy.nz _
    · intro i t
      cases i using Fin.addCases with
      | left i =>
        rw [Fin.append_left]
        exact inherit_sign (box t) (hv.signs i t)
      | right i =>
        rw [Fin.append_right]
        refine inherit_sign ?_ (hy.signs i t)
        have := box t
        rw [Pi.sub_apply]
        omega
    · simp only [Fin.sum_univ_add,Fin.append_left,Fin.append_right,hv.total,hy.total,add_sub_cancel]
    · intro i
      cases i using Fin.addCases <;> simp only [Fin.append_left,Fin.append_right]
      · exact vok _
      · exact yok _

end GroupOptimization.DeltaModularIP.Shared.splittingFromLongestPartitions_aux_Proof

namespace GroupOptimization.DeltaModularIP.Shared.interpolationFromSplitting_aux_Proof

open Matrix

def period (r a B : ℕ) : ℕ :=
  let b := a * B
  2 * (r + 1) * (b * b.factorial)

def PricedAt {N h r : ℕ} {G : Type} [AddCommGroup G]
    (T : Matrix (Fin h) (Fin N) ℤ) (W : Matrix (Fin r) (Fin N) ℤ)
    (γ : Fin N → G) (S : ℕ) : Prop :=
  ∀ (l u : Fin N → ℤ) (f : Fin h → ℤ) (t : Fin r → ℤ) (g : G) (c : Fin N → ℝ)
    {ι : Type} [Fintype ι] (x : ι → Fin N → ℤ) (w : ι → ℝ),
    (∀ j, l j ≤ u j) →
    (∀ i, x i ∈ Set.Icc l u ∧ T *ᵥ x i = f ∧ Gain.label γ (x i) = g ∧
      ∃ z : Fin r → ℤ, W *ᵥ x i = t + (S : ℤ) • z) →
    (∀ i, 0 ≤ w i) → ∑ i, w i = 1 →
    (∀ j, ∑ i, w i * ((W *ᵥ x i) j : ℝ) = (t j : ℝ)) →
    ∃ y, y ∈ Set.Icc l u ∧ T *ᵥ y = f ∧ Gain.label γ y = g ∧ W *ᵥ y = t ∧
      c ⬝ᵥ (fun j => (y j : ℝ)) ≤ ∑ i, w i * (c ⬝ᵥ fun j => (x i j : ℝ))

end GroupOptimization.DeltaModularIP.Shared.interpolationFromSplitting_aux_Proof

namespace GroupOptimization.DeltaModularIP.Shared.tuSectionForRowSpaces_aux_Proof

open Gain Terrain Finset Matrix

def copied {N h n : ℕ} (T : Matrix (Fin h) (Fin N) ℤ) (π : Fin n → Fin N)
    (τ : Fin n → ℤ) := signedCols (T.submatrix id π) τ

structure Coherent {n : ℕ} (F : Terminals.Frame n) (q : ℕ) : Prop where
  partition : Shore.Partition F.S
  privateRows : ∀ i, ∃ b, ∀ j ∉ F.S b, F.M i j = 0
  tu : F.M.IsTotallyUnimodular
  independent : LinearIndependent ℚ ((overQ F.P).fromRows (overQ F.M)).row
  exports : ∀ i z, Circuits.Circuit (Circuits.null F.M) z → (∀ j ∉ F.S i, z j = 0) →
    ∃ x ∈ F.terminals i, ∃ y ∈ F.terminals i, F.P *ᵥ z = x - y
  bound : F.packing q

def sectionHeight (c : ℕ) := 3*c + 2

def sectionRadius (d c : ℕ) := 2 * sectionHeight c + 3 + 4*d*sectionHeight c

def sectionTrials (r d c q : ℕ) :=
  1 + 8*d*sectionHeight c*r*(8*q+1)*(2*sectionRadius d c+3)

def sectionFactor (r d c q : ℕ) :=
  8*sectionHeight c*(1 + 64*d*sectionHeight c*sectionTrials r d c q)^q

def SectionSelection : Prop :=
  ∀ r d c q : ℕ, 0 < d → 0 < c →
    ∀ {m n N h k : ℕ} (A : Terminals.Frame m), Coherent A q →
    ∀ T : Matrix (Fin k) (Fin m) ℤ, Cap.rowSpace T = Binary.dual A.space →
    ∀ (π : Fin n → Fin m) (τ : Fin n → ℤ), (∀ i, |τ i| = 1) →
    let V := tuSectionForRowSpaces_aux_Proof.copied T π τ
    ∀ J : Finset (Fin n), V *ᵥ (fun i => if i ∈ J then 1 else 0) = 0 → PackLimit V J c →
    ∀ σ : Fin n → ℤ, (∀ i, |σ i| = 1) →
    let U := signedCols V σ
    ∀ (B : Matrix (Fin h) (Fin N) ℤ) (W : Matrix (Fin r) (Fin N) ℤ) (e : Fin n → Fin N),
    Component B U e → MaxMinors (fromRows B W) d →
    ∀ (η : ℝ) (x : Fin N → ℝ) (p : Fin r → ℤ),
    0 ≤ η → η ≤ 1 / (sectionFactor r d c q : ℝ) → On J (x ∘ e) →
    Leveled B W p η x →
      ∃ y : Fin N → ℝ, Within y x ∧ Leveled B W p (sectionFactor r d c q * η) y ∧
        HasTUBasis (Binary.dual (Cap.rowSpace (restrictCols
          (positions e (univ.filter (fun j => y j ≠ 0))) U)))

end GroupOptimization.DeltaModularIP.Shared.tuSectionForRowSpaces_aux_Proof

namespace GroupOptimization.DeltaModularIP.StableBox

open Matrix Module GroupSFM.Machine ResiduePatterns
open Polyhedra (intVec ratVec)
open Circuits (realMat)
open scoped Classical Pointwise

variable {n m t k g ν : ℕ} {E G : Type}

/-! ## Blocking and stable sets -/

/-- Section 15.2. A stable set attaining α_w(H). -/
def MaximumStable (H : SimpleGraph (Fin n)) (w : Fin n → ℤ) (S : Finset (Fin n)) : Prop :=
  H.IsIndepSet ↑S ∧ ∀ X : Finset (Fin n), H.IsIndepSet ↑X → weight w X ≤ weight w S

/-- Theorem 15.2. The edge masses are given as a symmetric array with zeros off edges.
The vertex weights are positive and the incident masses sum to them. -/
def Saturates (H : SimpleGraph (Fin n)) (w : Fin n → ℤ) (ω : Fin n → IP.Fractions n) : Prop :=
  (∀ i j, 0 ≤ (ω i).val j ∧ (ω i).val j = (ω j).val i ∧
    (¬ H.Adj i j → (ω i).val j = 0)) ∧ ∀ i, 0 < w i ∧ ∑ j, (ω i).val j = (w i : ℚ)

variable {H : SimpleGraph (Fin n)} {K : Type} [Ring K]

/-- Theorems 15.2 and 15.3. The adjacency matrix and the integral vertex weights. -/
def graphInput (H : SimpleGraph (Fin n)) (w : Fin n → ℤ) : Value :=
  .pair (.vec n fun i ↦ .vec n fun j ↦ .bit (decide (H.Adj i j))) (.integerVector w)

/-- Theorem 15.2. Each piece lists its vertices in cyclic order. The parallel vector
of rational coefficients is given by numerators and positive denominators. -/
def Packing.Output (P : Packing H ℚ) (out : Value) : Prop :=
  ∃ a : IP.Fractions P.size, a.val = P.coeff ∧
    out = .pair (.vec P.size fun j ↦
      .vec (P.piece j).length fun i ↦ .idx ((P.piece j).vertex i).val) (.fractions a)

/-- Theorem 15.3. Serve every attainable target with a maximizer on its fiber. -/
def ListsMaxima {X : Type} {A : Type} [Preorder A] (xs : List X) (feasible : X → Prop)
    (p : X → A) (ψ : X → G) : Prop :=
  ∀ r, (∃ x, feasible x ∧ ψ x = r) →
    ∃ x ∈ xs, ψ x = r ∧ ∀ y, feasible y → ψ y = r → p y ≤ p x

/-- Theorem 15.3. A term given by its vertex indices and its value on each bit pattern. -/
structure Term (n : ℕ) (G : Type) where
  arity : ℕ
  vertex : Fin arity ↪ Fin n
  value : Finset (Fin arity) → G

/-- Theorem 15.3. Read the bits of X at the specified vertices. -/
def Term.eval (f : Term n G) (X : Finset (Fin n)) : G :=
  f.value (Finset.univ.filter fun i ↦ f.vertex i ∈ X)

/-- Theorem 15.3. Pattern i uses bit j for the j-th specified vertex. -/
def Term.input (e : Fin m ≃ G) (f : Term n G) : Value :=
  .pair (.vec f.arity fun i ↦ .idx (f.vertex i).val)
    (.vec (2 ^ f.arity) fun i ↦
      .groupIndex e (f.value (Finset.univ.filter fun j ↦ i.val.testBit j.val)))

/-- Theorem 15.3, particular case. Return an optimal stable set of the required label
or the infeasibility tag. -/
def StableReply (H : SimpleGraph (Fin n)) (p : Fin n → ℤ) (ψ : Finset (Fin n) → G)
    (r : G) (out : Value) : Prop :=
  let feasible := fun X : Finset (Fin n) ↦ H.IsIndepSet ↑X ∧ ψ X = r
  (out = Value.selection (n := n) none ∧ ∀ X, ¬ feasible X) ∨
    ∃ X, out = .selection (some X) ∧ feasible X ∧ ∀ Y, feasible Y → weight p Y ≤ weight p X

/-! ## Readings and tables -/

/-- Theorem 15.4. The sum Ξ of widths. A crossed pair leaves no feasible points. -/
def Readings.Ξ (R : Readings n m) : ℕ :=
  ∑ i, (R.upper i - (R.lower i).getD (R.upper i)).toNat

/-- Theorem 15.4. Matrix and both bound arrays, with a missing lower bound tagged. -/
def Readings.input (R : Readings n m) : Value :=
  .pair (.integerMatrix R.A) (.pair (.integerVector R.upper)
    (.vec m fun i ↦ .pair (.bit (R.lower i).isSome) (.rat ((R.lower i).getD 0 : ℤ))))

/-- Section 16. Terminal values y₁,y₂,y₃ give (y₃−y₁,y₁−y₂,y₂−y₃). -/
def trace (y : Placement n) (x : Fin n → ℤ) : Triple :=
  let a := fun i ↦ match y i with
    | none => (0 : ℤ)
    | some (v, ε) => (ε : ℤ) * x v
  ![a 2 - a 0, a 0 - a 1, a 1 - a 2]

/-- Section 16. Each of the three slots is an empty vector or a singleton
containing a vertex and a sign bit. -/
def placementInput (y : Placement n) : Value :=
  .vec 3 fun i ↦ .ofList (fun (v, ε) ↦
    .pair (.idx v.val) (.bit (decide (ε = -1)))) (y i).toList

/-- Section 16. Finite entries have integral costs, even though the exchange
property of Definition 12.1 allows rational costs for individual steps. -/
def IntegralCosts (C : TraceTable G) : Prop := ∀ i, ∃ a : ℤ, (C.entry i).c = a

/-- Theorem 16.1. The allowed traces are precisely the zero-sum integer points
of a coordinate box. The cheapest option satisfies (16.1). -/
def OptionTable (C : TraceTable ℕ) : Prop :=
  IntegralCosts C ∧ (∃ l u : Triple, ∀ ξ, ξ ∈ C.domain ↔ ξ ∈ W ∧ l ≤ ξ ∧ ξ ≤ u) ∧
    RootInequalities C.cheapest

/-- Section 16.1. An option is identified by its position in the explicit table.
The natural numbers in the label field merely distinguish options at the same trace.
The given linear cost uses rational coefficients, with integral option costs. -/
structure Potentials (n m t : ℕ) where
  bounds : Readings n m
  upperOnly : ∀ i, bounds.lower i = none
  y : Fin t → Placement n
  consistent : ∀ j i i' v ε ε', y j i = some (v, ε) → y j i' = some (v, ε') → ε = ε'
  C : Fin t → TraceTable ℕ
  cost : IP.Fractions n

/-- Theorem 16.1. Integral potentials and one selection per table. -/
abbrev Potentials.Solution (P : Potentials n m t) :=
  (Fin n → ℤ) × ((j : Fin t) → Fin (P.C j).size)

/-- Theorem 16.1. A selection must realize the cyclic differences at its table. -/
def Potentials.Feasible (P : Potentials n m t) (z : P.Solution) : Prop :=
  intVec ℝ z.1 ∈ P.bounds.Q ∧ ∀ j, trace (P.y j) z.1 = ((P.C j).entry (z.2 j)).q

/-- Theorem 16.1. The trace ranges count in the boundedness hypothesis. -/
def Potentials.Bounded (P : Potentials n m t) : Prop :=
  Bornology.IsBounded {x ∈ P.bounds.Q | ∀ j,
    let a := fun i ↦ match P.y j i with
      | none => (0 : ℝ)
      | some (v, ε) => ((ε : ℤ) : ℝ) * x v
    ![a 2 - a 0, a 0 - a 1, a 1 - a 2] ∈
      convexHull ℝ (intVec ℝ '' (↑(P.C j).domain : Set Triple))}

/-- Theorem 16.1. The objective adds the option costs to the linear cost. -/
def Potentials.price (P : Potentials n m t) (z : P.Solution) : ℚ :=
  IP.evaluate P.cost.val z.1 + ∑ j, ((P.C j).entry (z.2 j)).c

/-- Theorem 16.1. Each term sees at most ν selections, including trace and option. -/
def Potentials.labels [AddCommGroup G] (P : Potentials n m t) (ν : ℕ)
    (ψ : P.Solution → G) : Prop :=
  ∃ γ : Fin n → G, AritySum ν
    (fun j (z : P.Solution) ↦ (((P.C j).entry (z.2 j)).q, (z.2 j).val))
    (ψ - fun z : P.Solution ↦ IP.evaluate γ z.1)

/-- Section 16. A selection lists the position of the chosen entry in each table. -/
def choices {s : Fin t → ℕ} (i : ∀ j, Fin (s j)) : Value :=
  .vec t fun j ↦ .idx (i j).val

/-- Theorem 16.1. Encode a feasible potential and the selected options. -/
def Potentials.output (P : Potentials n m t) (z : P.Solution) : Value :=
  .pair (.integerVector z.1) (choices z.2)

/-- Theorem 16.2. A placed table uses distinct vertices. An unplaced coordinate
must vanish on every entry. -/
def Placed (y : Placement n) (C : TraceTable G) : Prop :=
  (∀ i i' v ε ε', y i = some (v, ε) → y i' = some (v, ε') → i = i') ∧
    ∀ i, y i = none → ∀ j, (C.entry j).q i = 0

/-- Section 16.2. Add the signed trace coordinates at their vertices. -/
def balance (y : Fin t → Placement n) (ξ : Fin t → Triple) : Fin n → ℤ :=
  ∑ j, ∑ i, match y j i with
    | none => 0
    | some (v, ε) => ξ j i • signedUnit v ε

/-- Theorem 16.2. Entries carry group indices as well as their traces and costs. -/
def balanceInput [AddCommGroup G] (e : Fin m ≃ G) (y : Fin t → Placement n)
    (C : Fin t → TraceTable G) (b : Fin n → ℤ) (r : G) : Value :=
  .pair (.fixedTable e) (.pair (.vec t fun j ↦
    .pair (placementInput (y j)) (.vec (C j).size fun i ↦
      let z := (C j).entry i
      .pair (.integerVector z.q) (.pair (.groupIndex e z.h) (.rat z.c))))
    (.pair (.integerVector b) (.groupIndex e r)))

/-- Theorem 16.2. Report infeasibility or return a selection of least total cost
among those with prescribed balance and label. The first bit flags success. -/
def BalanceReply [AddCommGroup G] (y : Fin t → Placement n) (C : Fin t → TraceTable G)
    (b : Fin n → ℤ) (r : G) (out : Value) : Prop :=
  let feasible := fun i : ∀ j, Fin (C j).size ↦
    balance y (fun j ↦ ((C j).entry (i j)).q) = b ∧ (∑ j, ((C j).entry (i j)).h) = r
  let cost := fun i : ∀ j, Fin (C j).size ↦ ∑ j, ((C j).entry (i j)).c
  (out = .pair (.bit false) (.bit false) ∧ ¬ ∃ i, feasible i) ∨
    ∃ i, out = .pair (.bit true) (choices i) ∧ feasible i ∧ ∀ a, feasible a → cost i ≤ cost a

/-! ## Positive circuits and coupled lattices -/

/-- Section 17. Width of a nonempty rational polytope. For k > 0 the ranges of nonzero integral
forms attain a minimum since a common vertex denominator scales them to nonnegative integers.
For k = 0 there are no nonzero directions and the empty infimum in ℝ is zero. -/
def finiteWidth (K : Set (Fin k → ℝ)) : ℝ :=
  ⨅ a : {a : Fin k → ℤ // a ≠ 0},
    sSup ((fun x ↦ intVec ℝ a.val ⬝ᵥ x) '' K) - sInf ((fun x ↦ intVec ℝ a.val ⬝ᵥ x) '' K)

/-- Section 17. The empty set has width −∞, so it fails every finite lower bound.
The level polytopes in Lemma 17.5 and Theorems 17.10–17.11 contain zero and use
`finiteWidth` directly. -/
def WidthAtLeast (K : Set (Fin k → ℝ)) (r : ℝ) : Prop :=
  K.Nonempty ∧ r ≤ finiteWidth K

/-- Short name for the real width in calculations on nonempty polytopes. -/
abbrev width (K : Set (Fin k → ℝ)) : ℝ := finiteWidth K

/-- Theorem 17.2. A family of indicators has pairwise disjoint supports exactly
when its load in every coordinate is at most one. -/
def DisjointBound (P : (Fin n → ℤ) → Prop) (q : ℕ) : Prop :=
  ∀ (r : ℕ) (x : Fin r → Fin n → ℤ), (∀ j, P (x j)) →
    (∀ i, ∑ j, x j i ≤ 1) → r ≤ q

/-- Theorems 17.2 and 17.3. Real weights on indicators with load at most one
per coordinate. Repeated indicators simply add their weights. -/
def PackingBound (P : (Fin n → ℤ) → Prop) (c : ℝ) : Prop :=
  ∀ {I : Type} [Fintype I] (x : I → Fin n → ℤ) (w : I → ℝ),
    (∀ j, P (x j)) → (∀ j, 0 ≤ w j) → (∀ i, ∑ j, w j * (x j i : ℝ) ≤ 1) → ∑ j, w j ≤ c

/-- Section 17.2. Σ(T) consists of zero and all labels of words. -/
def wordLabels [AddCommGroup G] (T : Matrix (Fin m) (Fin n) ℤ) (γ : Fin n → G) : Set G :=
  insert 0 (IP.evaluate γ '' {x | Word T x})

/-! ## Width, interpolation and splitting -/

/-- Section 17.3. Integer kernel, allowing a stack of matrices as the argument. -/
def kerZ {I : Type} (T : Matrix I (Fin n) ℤ) : Submodule ℤ (Fin n → ℤ) :=
  LinearMap.ker T.mulVecLin

/-- Section 17.3. A primitive integral level direction is nonzero with gcd one. -/
def Primitive (ζ : Fin k → ℤ) : Prop :=
  ζ ≠ 0 ∧ Finset.univ.gcd (fun i ↦ (ζ i).natAbs) = 1

/-- Section 17.3. Conformal parts agree weakly in sign at every coordinate.
A partition has no zero parts. Its index counts multiplicity. -/
def Partition (Y : Submodule ℤ (Fin n → ℤ)) (x : Fin n → ℤ)
    (y : Fin m → Fin n → ℤ) : Prop :=
  (∑ i, y i) = x ∧ (∀ i, y i ∈ Y ∧ y i ≠ 0) ∧ ∀ i j e, 0 ≤ y i e * y j e

/-- Section 17.3. Every positive multiple of a primitive level splits conformally
into parts with multipliers between 1 and B. Subgroups of ℤⁿ are ℤ-submodules. -/
def SplittingBound (Y : Submodule ℤ (Fin n → ℤ)) (F : Matrix (Fin k) (Fin n) ℤ)
    (B : ℕ) : Prop :=
  1 ≤ B ∧ ∀ z ∈ Y, ∀ ζ, Primitive ζ → ∀ a : ℕ, 1 ≤ a → F *ᵥ z = a • ζ →
    ∃ (r : ℕ) (y : Fin r → Fin n → ℤ), Partition Y z y ∧
      ∀ i, ∃ j ∈ Finset.Icc 1 B, F *ᵥ y i = j • ζ

/-- Lemma 17.5. For general T the primitive circuit need not be binary.
Load is charged once per coordinate of its support, irrespective of magnitude. -/
def MarkedPacking (T : Matrix (Fin m) (Fin n) ℤ) (F : Matrix (Fin k) (Fin n) ℤ)
    (p : ℕ) (a : Fin k → ℤ) (mass : ℝ) : Prop :=
  ∃ (r : ℕ) (κ : Fin r → Fin n → ℤ) (w : Fin r → ℝ),
    (∀ i, Circuit (kernel T) (κ i) ∧ 0 ≤ κ i ∧ ¬ (p : ℤ) ∣ a ⬝ᵥ (F *ᵥ κ i)) ∧
    (∀ i, 0 ≤ w i) ∧ (∀ e, ∑ i, (if κ i e = 0 then 0 else w i) ≤ 1) ∧ mass ≤ ∑ i, w i

/-- Lemmas 17.6 and 17.7. The scaled bound B̂ = B_G · B_G! with B_G = |G|B. -/
def scaledBound (G : Type) [Fintype G] (B : ℕ) : ℕ :=
  let B₀ := Fintype.card G * B
  B₀ * B₀.factorial

/-- Lemmas 17.6 and 17.7. An integral residue class t + Sℤᵏ. -/
def residue (t : Fin k → ℤ) (S : ℕ) : Set (Fin k → ℤ) :=
  {z | ∃ w : Fin k → ℤ, z = t + S • w}

/-- Lemmas 17.6 and 17.7. The labelled integer points before imposing any
congruence on their levels. -/
def labelledBox [AddCommGroup G] (T : Matrix (Fin m) (Fin n) ℤ) (b : Fin m → ℤ)
    (γ : (Fin n → ℤ) →+ G) (r : G) (l u : Fin n → ℤ) : Set (Fin n → ℤ) :=
  {x | l ≤ x ∧ x ≤ u ∧ T *ᵥ x = b ∧ γ x = r}

/-- Lemma 17.6 and Proposition 18.5. A real convex combination of points in X of mean level t. -/
def Mixture {l : ℕ} (X : Set (Fin n → ℤ)) (F : Matrix (Fin k) (Fin n) ℤ) (t : Fin k → ℤ)
    (x : Fin l → Fin n → ℤ) (a : Fin l → ℝ) : Prop :=
  (∀ i, x i ∈ X ∧ 0 ≤ a i) ∧ (∑ i, a i) = 1 ∧
    (∑ i, a i • intVec ℝ (F *ᵥ x i)) = intVec ℝ t

/-- Lemma 17.7. Take the real convex hull of integer levels. -/
def levelHull (A : Set (Fin k → ℤ)) : Set (Fin k → ℝ) := convexHull ℝ (intVec ℝ '' A)

/-- Lemma 17.8. A longest partition maximizes the number of parts among all
conformal partitions of the same vector in Y. -/
def Longest (Y : Submodule ℤ (Fin n → ℤ)) (x : Fin n → ℤ)
    (y : Fin m → Fin n → ℤ) : Prop :=
  Partition Y x y ∧ ∀ {r : ℕ} (z : Fin r → Fin n → ℤ), Partition Y x z → r ≤ m

/-- Section 17.3. A Graver element is nonzero and has no two-part conformal partition. -/
def Graver (Y : Submodule ℤ (Fin n → ℤ)) (x : Fin n → ℤ) : Prop :=
  x ∈ Y ∧ x ≠ 0 ∧ ¬ ∃ y : Fin 2 → Fin n → ℤ, Partition Y x y

/-- Lemma 17.8. The box has the negative sum of the negative-sign parts and
the sum of the positive-sign parts as opposite corners, in either order per coordinate. -/
def PartBox (y : Fin m → Fin n → ℤ) (ε : Fin m → ℤˣ) : Set (Fin n → ℤ) :=
  let a := -(∑ i, if ε i = -1 then y i else 0)
  let b := ∑ i, if ε i = 1 then y i else 0
  {z | ∀ e, min (a e) (b e) ≤ z e ∧ z e ≤ max (a e) (b e)}

/-- Lemma 17.8. Test any selection of parts of a longest partition with independent
levels. The rational combination has a level in sℤᵏ, represented by s times v. -/
def PartitionTest (Y : Submodule ℤ (Fin n → ℤ)) (F : Matrix (Fin k) (Fin n) ℤ)
    (ρ : ℝ) (s : ℕ) : Prop :=
  ∀ x ∈ Y, ∀ {m : ℕ} (y : Fin m → Fin n → ℤ), Longest Y x y →
    ∀ {r : ℕ} (ι : Fin r ↪ Fin m) (ε : Fin r → ℤˣ) (α : Fin r → ℚ),
      LinearIndependent ℚ (fun i ↦ intVec ℚ (F *ᵥ y (ι i))) →
      (∀ i, 0 ≤ α i) → (∑ i, (α i : ℝ)) ≤ ρ → ∀ v : Fin k → ℤ,
      (∑ i, (α i * ((ε i : ℤ) : ℚ)) • intVec ℚ (F *ᵥ y (ι i))) = intVec ℚ (s • v) →
      ∃ z ∈ Y, F *ᵥ z = s • v ∧ z ∈ PartBox (y ∘ ι) ε

/-- Lemma 17.9. Each copy is a signed unit column, and every original row occurs. -/
def CopyMatrix (C : Matrix (Fin n) (Fin m) ℤ) : Prop :=
  (∀ j, ∃ i ε, C.col j = signedUnit i ε) ∧ ∀ i, ∃ j, C i j ≠ 0

/-- Lemmas 17.9, 18.3 and 18.4. No c + 1 nonzero binary vectors of the space
have pairwise disjoint supports. -/
def FewWords (R : RationalSpace E) (c : ℕ) : Prop :=
  ¬ ∃ y : Fin (c + 1) → E → ℤ,
    (∀ i, Binary (y i) ∧ y i ≠ 0 ∧ y i ∈ lattice R) ∧
    Pairwise fun i j ↦ Disjoint (Function.support (y i)) (Function.support (y j))

/-- Lemmas 17.9 and 18.4. The diagonal sign matrix acts on all copies. -/
def signs (ε : Fin m → ℤˣ) : Matrix (Fin m) (Fin m) ℤ := diagonal fun i ↦ (ε i : ℤ)

/-- Lemma 17.9. Test the unsigned section for ones and few disjoint words.
After signing, round any small nonnegative vector of divisible level on J to a
binary vector on J of the same level. The rounded vector may be zero. -/
def CopyTest (Θ : Matrix (Fin m) (Fin n) ℤ) (F : Matrix (Fin k) (Fin n) ℤ)
    (ρ : ℝ) (s : ℕ) : Prop :=
  ∀ {r : ℕ} (C : Matrix (Fin n) (Fin r) ℤ), CopyMatrix C → ∀ J : Set (Fin r),
    let R := sect (kernel (Θ * C)) J
    1 ∈ R → FewWords R k → ∀ ε : Fin r → ℤˣ,
      let T' := Θ * C * signs ε
      let F' := F * C * signs ε
      ∀ x : Fin r → ℝ, 0 ≤ x → realMat T' *ᵥ x = 0 → Function.support x ⊆ J →
        ‖x‖ ≤ ρ → ∀ v : Fin k → ℤ, realMat F' *ᵥ x = intVec ℝ (s • v) →
          ∃ z, Binary z ∧ T' *ᵥ z = 0 ∧ Function.support z ⊆ J ∧ F' *ᵥ z = s • v

/-! ## Uniform bounds for TU matrices with extra rows -/

/-- Theorem 17.10(1). The d real affine hyperplanes have nonzero normals. -/
def Covered (A : Set (Fin k → ℤ)) (d : ℕ) : Prop :=
  ∃ (a : Fin d → Fin k → ℝ) (b : Fin d → ℝ),
    (∀ i, a i ≠ 0) ∧ ∀ x ∈ A, ∃ i, a i ⬝ᵥ intVec ℝ x = b i

/-- Theorem 17.10(1). At fixed margin and cover size one bound works in all
ranks from 1 through k and for all dimensions of T. -/
def CoverBound (k D : ℕ) : Prop :=
  ∀ ϑ : ℝ, 0 < ϑ → ϑ ≤ 1/2 → ∀ d : ℕ, 1 ≤ d → ∃ w : ℝ,
    ∀ {r n m : ℕ} (T : Matrix (Fin m) (Fin n) ℤ) (F : Matrix (Fin r) (Fin n) ℤ),
      1 ≤ r → r ≤ k → Admissible D T F → Margin T ϑ → Covered (wordLevels T F) d →
        finiteWidth (levelPolytope T F) ≤ w

/-- Theorem 17.10(2). For nonzero real polynomials vanishing on the word levels
and zero, the uniform width bound is linear in the total degree. -/
def PolynomialBound (k D : ℕ) : Prop :=
  ∀ ϑ : ℝ, 0 < ϑ → ϑ ≤ 1/2 → ∃ w : ℝ, ∀ {r n m : ℕ}
    (T : Matrix (Fin m) (Fin n) ℤ) (F : Matrix (Fin r) (Fin n) ℤ),
    1 ≤ r → r ≤ k → Admissible D T F → Margin T ϑ → ∀ p : MvPolynomial (Fin r) ℝ,
      p ≠ 0 → 1 ≤ p.totalDegree → (∀ x ∈ wordLevels T F, MvPolynomial.eval (intVec ℝ x) p = 0) →
        finiteWidth (levelPolytope T F) ≤ w * p.totalDegree

/-- Theorem 17.11(iii). For each Q the two widths diverge together in the stated
direction. The numbers of rows and columns of T may vary along the sequence. -/
def WidthTransfer (k D : ℕ) : Prop :=
  ∀ Q : ℕ, 1 ≤ Q → ∀ (m n : ℕ → ℕ) (T : ∀ i, Matrix (Fin (m i)) (Fin (n i)) ℤ)
    (F : ∀ i, Matrix (Fin k) (Fin (n i)) ℤ), (∀ i, Admissible D (T i) (F i)) →
    Filter.Tendsto (fun i ↦ finiteWidth (levelPolytope (T i) (F i))) Filter.atTop Filter.atTop →
    Filter.Tendsto (fun i ↦
      finiteWidth (levelHull (wordLevels (T i) (F i) ∩ residue 0 Q))) Filter.atTop Filter.atTop

/-! ## Whole spaces, zero pins and exact slices -/

/-- Theorem 18.2. A bit selects the kernel or row space. Presence masks for
terminal signs and finite endpoints let the machine branch before projecting
a sign or endpoint from a pair. They encode just the given lists and bounds. -/
def wholeSpaceInput (S : TUBlocks n) (useKernel : Bool) (B : Box n) : Value :=
  .pair (.pair S.terminalMask S.input) (.pair (.bit useKernel) (.pair B.boundMask B.input))

/-- Section 18.2. A TU kernel has a totally unimodular system of defining rows. -/
def TUKernel [Fintype E] (R : RationalSpace E) : Prop :=
  ∃ (r : ℕ) (T : Matrix (Fin r) E ℤ), TU T ∧ R = kernel T

/-- Lemmas 18.3 and 18.4. Multiply coordinates by their respective signs. -/
def signedSpace [Fintype E] (R : RationalSpace E) (ε : E → ℤˣ) : RationalSpace E :=
  R.map (overQ (diagonal fun i ↦ (ε i : ℤ))).mulVecLin

/-- Lemma 18.3. Pin P to zero and discard it. Every further section, including
the whole remaining set, stays a TU kernel under arbitrary sign changes. -/
def LeavesTUKernel (R : RationalSpace (Fin n)) (pins : ℕ) : Prop :=
  ∃ P : Set (Fin n), P.ncard ≤ pins ∧ TUKernel (sect R Pᶜ) ∧
    ∀ J ⊆ Pᶜ, ∀ ε : J → ℤˣ, TUKernel (signedSpace (sect R J) ε)

/-! ## The least modulus for affine pricing -/

/-- Section 18.3. The relaxation Xⱼ keeps exactly the points whose level is
congruent to t modulo j. -/
def atModulus (X : Set (Fin n → ℤ)) (F : Matrix (Fin k) (Fin n) ℤ) (t : Fin k → ℤ)
    (j : ℕ) : Set (Fin n → ℤ) :=
  {x ∈ X | F *ᵥ x ∈ residue t j}

/-- Section 18.3. The exact slice X₌ imposes equality in every row of F. -/
def exactSlice (X : Set (Fin n → ℤ)) (F : Matrix (Fin k) (Fin n) ℤ) (t : Fin k → ℤ) :
    Set (Fin n → ℤ) :=
  {x ∈ X | F *ᵥ x = t}

/-- Equation (18.1). Compute the minimum profit at box endpoints. For x ∈ [ℓ,u], the
low digits of a(x) − 1 give the shifted coordinates. Index i starts at zero. -/
def refinedProfit (p ℓ u x : Fin n → ℤ) : ℤ :=
  let Q := 2 + ∑ i, (u i - ℓ i)
  let pMin := ∑ i, min (p i * ℓ i) (p i * u i)
  1 + Q^n * (p ⬝ᵥ x - pMin) + ∑ i, Q^i.val * (x i - ℓ i)

/-- Equation (18.2). At target t (τ), an exact price certificate has nonnegative
intercept z (λ₀), bounds a on Xⱼ, and has z = 0 or is tight at an exact point. -/
def ExactPriceCertificate (X : Set (Fin n → ℤ)) (F : Matrix (Fin k) (Fin n) ℤ)
    (t : Fin k → ℤ) (a : (Fin n → ℤ) → ℤ) (j : ℕ) (z : ℚ) («λ» : Fin k → ℚ) : Prop :=
  0 ≤ z ∧ (∀ x ∈ atModulus X F t j, (a x : ℚ) ≤ z + «λ» ⬝ᵥ intVec ℚ (F *ᵥ x - t)) ∧
    (z = 0 ∨ ∃ x ∈ exactSlice X F t, z = a x)

/-- Proposition 18.5. At the promised modulus M (j₀), every mixture on X_M of mean
level t (τ) has mean refined profit at most the refined profit of some exact point. -/
def ExactMixtures (X : Set (Fin n → ℤ)) (F : Matrix (Fin k) (Fin n) ℤ) (t : Fin k → ℤ)
    (a : (Fin n → ℤ) → ℤ) (M : ℕ) : Prop :=
  ∀ {r : ℕ} (x : Fin r → Fin n → ℤ) (w : Fin r → ℝ),
    Mixture (atModulus X F t M) F t x w →
      ∃ y ∈ exactSlice X F t, (∑ i, w i * a (x i)) ≤ (a y : ℝ)

/-- Proposition 18.5. A false tag reports emptiness. A true tag is followed by
a maximizer of the given integral linear objective. -/
def MaxReply (Y : Set (Fin n → ℤ)) (c : Fin n → ℤ) (reply : Value) : Prop :=
  (Y = ∅ ∧ reply = .pair (.bit false) (.bit false)) ∨
    ∃ x ∈ Y, reply = .pair (.bit true) (.integerVector x) ∧ ∀ y ∈ Y, c ⬝ᵥ y ≤ c ⬝ᵥ x

/-- Proposition 18.5. A true request supplies j ≥ 1 and an integral objective
on Xⱼ. A false request tests membership of one integer vector in X. -/
def PricingRequest (X : Set (Fin n → ℤ)) (F : Matrix (Fin k) (Fin n) ℤ) (t : Fin k → ℤ)
    (optimize : Bool) (query reply : Value) : Prop :=
  if optimize then
    ∃ (j : ℕ) (c : Fin n → ℤ), 1 ≤ j ∧
      query = .pair (.bit true) (.pair (.idx j) (.integerVector c)) ∧
      MaxReply (atModulus X F t j) c reply
  else
    ∃ x : Fin n → ℤ, query = .pair (.bit false) (.integerVector x) ∧
      reply = .bit (decide (x ∈ X))

/-- Proposition 18.5. Use the same program and replies with each of two counts.
The machine cannot inspect its counters. True counts optimizations, false counts
membership tests. Both charges include the words of every request and reply. -/
def pricingOracle (X : Set (Fin n → ℤ)) (F : Matrix (Fin k) (Fin n) ℤ) (t : Fin k → ℤ)
    (countOptimizations : Bool) (query : Value) (cost : Cost) (reply : Value) : Prop :=
  ∃ opt : Bool, PricingRequest X F t opt query reply ∧
    cost = { Cost.answer query reply with calls := if opt = countOptimizations then 1 else 0 }

/-- Proposition 18.5. The explicit input omits X, |FX| and the promised modulus M. -/
def sliceInput (F : Matrix (Fin k) (Fin n) ℤ) (t : Fin k → ℤ) (p ℓ u : Fin n → ℤ) : Value :=
  .pair (.integerMatrix F) (.pair (.integerVector t)
    (.pair (.integerVector p) (.pair (.integerVector ℓ) (.integerVector u))))

/-- Proposition 18.5 and Corollary 1.4. Return the least positive modulus m (j*)
with an exact certificate, its intercept z (λ₀) and all rational multipliers. Zero
certifies emptiness, and any exact point attaining z maximizes the original profit. -/
def PriceReply (X : Set (Fin n → ℤ)) (F : Matrix (Fin k) (Fin n) ℤ) (t : Fin k → ℤ)
    (p ℓ u : Fin n → ℤ) (m : ℕ) (out : Value) : Prop :=
  let a := refinedProfit p ℓ u
  ∃ (z : ℚ) («λ» : Fin k → ℚ), out = .pair (.idx m) (.pair (.rat z) (.rats «λ»)) ∧
    1 ≤ m ∧ ExactPriceCertificate X F t a m z «λ» ∧
    (∀ j : ℕ, 1 ≤ j → ∀ b μ', ExactPriceCertificate X F t a j b μ' → m ≤ j) ∧
    (z = 0 → exactSlice X F t = ∅) ∧
    ∀ x ∈ exactSlice X F t, z = a x → ∀ y ∈ exactSlice X F t, p ⬝ᵥ y ≤ p ⬝ᵥ x

namespace Slices

variable (S : Slices n) (B : Box n) (L R : RationalSpace (Fin n))

/-- Corollary 1.4. X on slice i uses the translate vᵢ + R and the original
group equation on the whole point, even when R has both kinds of factors. -/
def X (i : Fin S.count) : Set (Fin n → ℤ) :=
  {y | intVec ℚ y - (S.v i).val ∈ R ∧ S.ℓ ≤ y ∧ y ≤ S.u ∧ label B.labels y = B.labels.r}

/-- Corollary 1.4. K depends only on D. The exact slices are pairwise disjoint
and their union is precisely the remaining feasible set. Empty slices are allowed. -/
def Partitions (K : ℕ) : Prop :=
  -- The coordinate bijection lists the nonempty sides, false for row space and true for kernel.
  Function.Injective S.blocks.useKernel ∧ (∀ i, (S.blocks.system i).System) ∧
    (∀ x, x ∈ R ↔ ∀ i, (fun j ↦ x (S.blocks.coord ⟨i, j⟩)) ∈
      (S.blocks.system i).space (S.blocks.useKernel i)) ∧
    S.k ≤ K ∧ (∀ i j, (S.F i j).natAbs ≤ K) ∧
    (∀ i, (S.v i).val - B.y₀.val ∈ L) ∧
    let slice := fun i ↦ exactSlice (S.X B R i) S.F (S.t i)
    Pairwise (fun i j ↦ Disjoint (slice i) (slice j)) ∧
    (⋃ i, slice i) = {y | B.Feasible L y ∧ S.ℓ ≤ y ∧ y ≤ S.u}

/-- Corollary 1.4. Implement every request by an oracle-free program on the
returned data, group labels, slice index and query. Charge its full execution
and count one optimization exactly for a linear objective on a relaxation. -/
def request (i : Fin S.count) (solve : Program) (query : Value) (cost : Cost)
    (reply : Value) : Prop :=
  ∃ (opt : Bool) (run : Cost), PricingRequest (S.X B R i) S.F (S.t i) opt query reply ∧
    solve.Exec (start (.pair S.output (.pair B.labels.input (.pair (.idx i.val) query))))
      run reply ∧ run.calls = 0 ∧
    cost = run.join { Cost.answer query reply with calls := if opt then 1 else 0 }

end Slices

/-- Corollary 1.4. Supply either presentation from Theorem 1.2, with presence
bits for the finite endpoints as in Appendix A. -/
def boxPricingInput (A : Presentation n m) (B : Box n) : Value :=
  B.problemInput A

/-! ## Radix encoding for stable sets and pricing -/

namespace simultaneousStableSets_aux_data

open Finset StableBoxApp

private def simultaneousStableSets_aux_digits (Q : ℤ) (x : Fin n → ℤ) : ℤ :=
  ∑ i, Q^i.val * x i

private theorem simultaneousStableSets_aux_split (Q : ℤ) (x : Fin (n+1) → ℤ) :
    simultaneousStableSets_aux_digits Q x =
      x 0 + Q * simultaneousStableSets_aux_digits Q (x ∘ Fin.succ) := by
  rw [simultaneousStableSets_aux_digits,Fin.sum_univ_succ,
    simultaneousStableSets_aux_digits,mul_sum]
  simp [pow_succ',mul_assoc]

private theorem simultaneousStableSets_aux_range {Q : ℤ} {x : Fin n → ℤ}
    (hq : 0 < Q) (hx : ∀ i, 0 ≤ x i ∧ x i < Q) :
    0 ≤ simultaneousStableSets_aux_digits Q x ∧
      simultaneousStableSets_aux_digits Q x < Q^n := by
  induction n with
  | zero => simp [simultaneousStableSets_aux_digits]
  | succ n ih =>
    rw [simultaneousStableSets_aux_split,pow_succ']
    have h := ih (x := x ∘ Fin.succ) (fun i ↦ hx i.succ)
    have a := hx 0
    refine ⟨add_nonneg a.1 (mul_nonneg hq.le h.1),?_⟩
    have e := mul_le_mul_of_nonneg_left (Int.add_one_le_of_lt h.2) hq.le
    rw [mul_add,mul_one] at e
    omega

private theorem simultaneousStableSets_aux_decode {Q : ℤ} {x : Fin n → ℤ}
    (hq : 0 < Q) (hx : ∀ i, 0 ≤ x i ∧ x i < Q) (v : ℤ) (j : Fin n) :
    (simultaneousStableSets_aux_digits Q x + Q^n * v) / Q^j.val % Q = x j := by
  induction n with
  | zero => exact Fin.elim0 j
  | succ n ih =>
    rw [simultaneousStableSets_aux_split,pow_succ',add_assoc,mul_assoc,← mul_add]
    cases j using Fin.cases with
    | zero =>
      rw [Fin.val_zero,pow_zero,Int.ediv_one,Int.add_mul_emod_self_left,
        Int.emod_eq_of_lt (hx 0).1 (hx 0).2]
    | succ j =>
      rw [Fin.val_succ,pow_succ',← Int.ediv_ediv_of_nonneg hq.le,Int.add_mul_ediv_left _ _ hq.ne',
        Int.ediv_eq_zero_of_lt (hx 0).1 (hx 0).2,zero_add]
      exact ih (x := x ∘ Fin.succ) (fun i ↦ hx i.succ) j

end simultaneousStableSets_aux_data

/-! ## Minor bounds and lattice splitting -/

namespace largeWidthForcesMarkedPacking_aux_Proof

open Shared Shared.Gain Finset

private theorem largeWidthForcesMarkedPacking_aux_max {I : Type} [Fintype I] [DecidableEq I]
    {A : Matrix I (Fin n) ℤ} (full : LinearIndependent ℚ (overQ A).row) :
    MaxMinors A (rankMinorMax A) := by
  constructor
  · obtain ⟨J, hJ⟩ := (GroupConstrainedIP.MinorBounds.independent_iff_square (overQ A)ᵀ).mp full
    rw [← transpose_submatrix, det_transpose] at hJ
    refine ⟨J, Int.cast_ne_zero (α := ℚ) |>.mp ?_⟩
    rw [Int.cast_det]
    exact hJ
  · intro J
    have hr : Fintype.card I = (overQ A).rank := by
      rw [rank_eq_finrank_span_row, finrank_span_eq_card full]
    rw [← det_submatrix_equiv_self (Fintype.equivFin I).symm]
    exact (rankMinorMax_le_iff A _).mp le_rfl _ hr _ _

end largeWidthForcesMarkedPacking_aux_Proof
open Shared.splittingFromLongestPartitions_aux_Proof

private theorem splittingFromLongestPartitions_aux_primitive {p : Fin k → ℤ} :
    Primitive p ↔ ∃ q, q ⬝ᵥ p = 1 := by
  constructor
  · rintro ⟨hn, hg⟩
    obtain ⟨v, q, j, _, hq, hv⟩ := Shared.Gain.primitive_gain p hn
    have hd : j ∣ Finset.univ.gcd (fun i ↦ (p i).natAbs) := by
      apply Finset.dvd_gcd
      intro i _
      rw [hv, Pi.smul_apply, smul_eq_mul, Int.natAbs_mul, Int.natAbs_natCast]
      exact dvd_mul_right _ _
    rw [hg] at hd
    rw [Nat.eq_one_of_dvd_one hd, Nat.cast_one, one_smul] at hv
    exact ⟨q, hv.symm ▸ hq⟩
  · rintro ⟨q, hq⟩
    refine ⟨by rintro rfl; simp at hq, Nat.eq_one_of_dvd_one ?_⟩
    apply Int.natCast_dvd_natCast.mp
    rw [Nat.cast_one, ← hq]
    apply Finset.dvd_sum
    intro i hi
    apply dvd_mul_of_dvd_right
    rw [← Int.natAbs_dvd_natAbs, Int.natAbs_natCast]
    exact Finset.gcd_dvd hi

private theorem splittingFromLongestPartitions_aux_parts {Y : Submodule ℤ (Fin n → ℤ)}
    {x : Fin n → ℤ} {y : Fin m → Fin n → ℤ} : Partition Y x y ↔ Parts Y x y := by
  constructor
  · rintro ⟨total, mem, sign⟩
    refine ⟨fun i ↦ (mem i).1, fun i ↦ (mem i).2, ?_, total⟩
    intro i j
    have eq : ∑ a, y a j = x j := by simpa [Finset.sum_apply] using congrFun total j
    constructor
    · intro hx
      by_contra! hn
      have hn' (a) : y a j ≤ 0 := nonpos_of_mul_nonneg_right (sign i a j) hn
      exact (Finset.sum_neg' (fun a _ ↦ hn' a) ⟨i, Finset.mem_univ i, hn⟩).not_ge
        (hx.trans_eq eq.symm)
    · intro hx
      by_contra! hp
      have hp' (a) : 0 ≤ y a j := nonneg_of_mul_nonneg_right (sign i a j) hp
      exact (Finset.sum_pos' (fun a _ ↦ hp' a) ⟨i, Finset.mem_univ i, hp⟩).not_ge
        (eq.trans_le hx)
  · intro h
    refine ⟨h.total, fun i ↦ ⟨h.mem i, h.nz i⟩, fun i j e ↦ ?_⟩
    rcases le_total 0 (x e) with he | he
    · exact mul_nonneg ((h.signs i e).1 he) ((h.signs j e).1 he)
    · exact mul_nonneg_of_nonpos_of_nonpos ((h.signs i e).2 he) ((h.signs j e).2 he)

private theorem splittingFromLongestPartitions_aux_bound {Y : Submodule ℤ (Fin n → ℤ)}
    {F : Matrix (Fin k) (Fin n) ℤ} {B : ℕ} :
    SplittingBound Y F B ↔ 1 ≤ B ∧ LatticeSplits Y F B := by
  unfold SplittingBound
  apply and_congr_right
  intro _
  constructor
  · intro sp x hx p q a ha hq he
    obtain ⟨m, f, hf, h⟩ := sp x hx p
      (splittingFromLongestPartitions_aux_primitive.mpr ⟨q, hq⟩) a ha (by simpa using he)
    refine ⟨m, f, splittingFromLongestPartitions_aux_parts.mp hf, fun i ↦ ?_⟩
    obtain ⟨j, hj, eq⟩ := h i
    exact ⟨j, (Finset.mem_Icc.mp hj).1, (Finset.mem_Icc.mp hj).2, by simpa using eq⟩
  · intro sp x hx p hp a ha he
    obtain ⟨q, hq⟩ := splittingFromLongestPartitions_aux_primitive.mp hp
    obtain ⟨m, f, hf, h⟩ := sp x hx p q a ha hq (by simpa using he)
    refine ⟨m, f, splittingFromLongestPartitions_aux_parts.mpr hf, fun i ↦ ?_⟩
    obtain ⟨j, hj, hB, eq⟩ := h i
    exact ⟨j, Finset.mem_Icc.mpr ⟨hj, hB⟩, by simpa using eq⟩

private theorem splittingAndRounding_aux_kernel {T : Matrix (Fin m) (Fin n) ℤ}
    {z : Fin n → ℤ} : intVec ℚ z ∈ kernel T ↔ T *ᵥ z = 0 := by
  change overQ T *ᵥ intVec ℚ z = 0 ↔ _
  have eq : intVec ℚ (T *ᵥ z) = overQ T *ᵥ intVec ℚ z :=
    funext ((Int.castRingHom ℚ).map_mulVec T z)
  rw [← eq]
  simp [funext_iff, intVec]

end GroupOptimization.DeltaModularIP.StableBox
