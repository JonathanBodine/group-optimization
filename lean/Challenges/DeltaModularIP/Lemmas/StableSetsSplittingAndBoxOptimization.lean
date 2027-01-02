module

public import Challenges.DeltaModularIP.Shared.PackingGains
public import Challenges.DeltaModularIP.Shared.StableSets
public import Challenges.DeltaModularIP.Shared.Tests
public import Challenges.DeltaModularIP.Shared.SumTrees

/-!
# Pricing stable sets, a common box and coupling on arms (Appendix Q)

The proof of Theorem 15.3 gives (Q.1). Appendix Q.2 numbers Claims 1 and 2 in the proof of
Theorem 15.4. Appendix Q.6 couples requests on arms of a central bag in the proof of Theorem 17.3.
-/

@[expose] public section

noncomputable section

namespace GroupOptimization.DeltaModularIP

open Matrix
open Polyhedra (intVec)
open scoped Classical symmDiff

open StableBox (AritySum BlocksPositiveSets OddPackingAtMost weight Readings
  linkGraph ComponentPacking IsReading)

namespace StableBoxApp

variable {n : ℕ} {G : Type}

/-! ## Appendix Q.1. Simultaneous lists of stable sets -/

/-- Appendix Q.1, “Local blocking”. A positive constant c_* satisfies the blocking property
of Lemma 15.1 for every group of order at most g and every sum ψ of ν-ary terms.
If every positive member of ℒ changes the label, at most c_* elements meet them all. -/
def BlockingBound (g ν cStar : ℕ) : Prop :=
  1 ≤ cStar ∧ ∀ {E G : Type} [Fintype E] [AddCommGroup G] [Fintype G],
    Fintype.card G ≤ g → ∀ ψ : Finset E → G, AritySum ν (fun i X ↦ i ∈ X) ψ →
    BlocksPositiveSets ψ cStar

/-- Appendix Q.1. The perturbed profits p′ break ties in the given vertex order.
The paper's v₁,…,vₙ are numbered from zero, so the exponent i − 1 is i.val. -/
def perturbedProfit (p : Fin n → ℤ) (i : Fin n) : ℤ :=
  2 ^ n * p i + 2 ^ i.val

/-- Appendix Q.1, local blocking. Y is the unique p′-optimum of the query (ψ, r). -/
def UniqueOptimum (H : SimpleGraph (Fin n)) (p' : Fin n → ℤ)
    (ψ : Finset (Fin n) → G) (r : G) (Y : Finset (Fin n)) : Prop :=
  H.IsIndepSet Y ∧ ψ Y = r ∧
    ∀ X : Finset (Fin n), H.IsIndepSet X → ψ X = r → X ≠ Y →
      weight p' X < weight p' Y

/-- Appendix Q.1. The gain f(X) from flipping X at Y. -/
def flipGain (p' : Fin n → ℤ) (Y X : Finset (Fin n)) : ℤ :=
  weight p' (X \ Y) - weight p' (X ∩ Y)

/-- Appendix Q.1. A closed flip contains every neighbor in Y of each vertex it adds. -/
def ClosedFlip (H : SimpleGraph (Fin n)) (Y X : Finset (Fin n)) : Prop :=
  ∀ i ∈ Y, ∀ j ∉ Y, H.Adj i j → j ∈ X → i ∈ X

/-- Appendix Q.1, pricing. 𝓜(J) is the largest gain over closed sets avoiding the pins J.
The empty set is always available. -/
def 𝓜 (H : SimpleGraph (Fin n)) (p' : Fin n → ℤ) (Y J : Finset (Fin n)) : ℤ :=
  (Finset.univ.filter fun X ↦ ClosedFlip H Y X ∧ Disjoint X J).sup'
    ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [ClosedFlip]⟩⟩ (flipGain p' Y)

/-- Appendix Q.1, pricing. I(π) maximizes priced profit over all stable sets S.
A vertex incurs its price exactly when S and Y disagree there. The prices are
rational since the drops are integral and η is a ratio of integers. -/
def I (H : SimpleGraph (Fin n)) (p' : Fin n → ℤ) (Y : Finset (Fin n)) (π : Fin n → ℚ) : ℚ :=
  (Finset.univ.filter fun S : Finset (Fin n) ↦ H.IsIndepSet S).sup'
    ⟨∅, by simp [SimpleGraph.isIndepSet_iff]⟩ fun S ↦
      (weight p' S : ℚ) - ∑ i ∈ S ∆ Y, π i

end StableBoxApp

open StableBoxApp

/-- Equation (Q.1) (Pricing). In the proof of Theorem 15.3 (Simultaneous lists
of stable sets), fix an attainable query and its unique p′-optimum Y. Under the
packing and query bounds of that theorem, for any c_* satisfying `BlockingBound` there are
nonnegative prices on fewer than 4c_* pins whose sum plus four times the priced
improvement over Y is at most the largest gain of a closed flip. -/
theorem stableSetPrices {n q g ν cStar : ℕ} {G : Type} [AddCommGroup G] [Fintype G]
    (hg : 1 ≤ g) (hν : 1 ≤ ν) (hc : BlockingBound g ν cStar)
    (H : SimpleGraph (Fin n)) (hH : OddPackingAtMost H q) (p : Fin n → ℤ)
    (ψ : Finset (Fin n) → G) (hG : Fintype.card G ≤ g) (hψ : AritySum ν (fun i X ↦ i ∈ X) ψ)
    (r : G) (Y : Finset (Fin n)) (hY : UniqueOptimum H (perturbedProfit p) ψ r Y) :
    let p' := perturbedProfit p
    ∃ (J : Finset (Fin n)) (π : Fin n → ℚ), J.card < 4 * cStar ∧
      0 ≤ π ∧ (∀ i ∉ J, π i = 0) ∧
      (∑ i ∈ J, π i) + 4 * (I H p' Y π - (weight p' Y : ℚ)) ≤ 𝓜 H p' Y ∅ := by
  sorry

namespace StableBoxApp

variable {n m : ℕ} {G : Type}

/-! ## Appendix Q.2. Two-variable systems with group-valued labels -/

/-- Appendix Q.2, a common box. Standing assumptions of the proof of Theorem 15.4
at Claims 1 and 2. The vertex x* maximizes c on 𝒬. Among the optimal integral
points of label r, x minimizes the ℓ₁ distance to x*. -/
structure CommonBox [AddCommGroup G] [Fintype G] (q g ν : ℕ)
    (R : Readings n m) (c : Fin n → ℤ) (ψ : (Fin n → ℤ) → G) (r : G)
    (xStar : Fin n → ℝ) (x : Fin n → ℤ) : Prop where
  groupBound : 1 ≤ g
  arity : 1 ≤ ν
  bounded : Bornology.IsBounded R.Q
  -- Fin.elim0 supplies no tables, leaving precisely the pair readings as edges.
  packing : ComponentPacking (linkGraph R.A Fin.elim0) q
  order : Fintype.card G ≤ g
  query : R.labels ν ψ
  vertex : xStar ∈ R.Q.extremePoints ℝ
  maximum : IsMaxOn (fun y ↦ intVec ℝ c ⬝ᵥ y) R.Q xStar
  feasible : intVec ℝ x ∈ R.Q
  target : ψ x = r
  optimal : ∀ y, intVec ℝ y ∈ R.Q → ψ y = r → c ⬝ᵥ y ≤ c ⬝ᵥ x
  nearest : ∀ y, intVec ℝ y ∈ R.Q → ψ y = r → c ⬝ᵥ y = c ⬝ᵥ x →
    (∑ i, |(x i : ℝ) - xStar i|) ≤ ∑ i, |(y i : ℝ) - xStar i|

/-- Appendix Q.2. Integer levels 1 ≤ j ≤ maxᵢ |aᵢ|. Taking the maximum of
the floors also gives an empty level set when there are no coordinates. -/
def levels (a : Fin n → ℝ) : Finset ℕ :=
  Finset.Icc 1 (Finset.univ.sup fun i ↦ ⌊|a i|⌋₊)

/-- Appendix Q.2, a common box. At level j, vʲ keeps the sign of aᵢ where
|aᵢ| ≥ j and vanishes elsewhere. Different levels may give the same vector. -/
def signedThreshold (a : Fin n → ℝ) (j : ℕ) (i : Fin n) : ℤ :=
  if (j : ℝ) ≤ |a i| then (SignType.sign (a i) : ℤ) else 0

end StableBoxApp

/-- Appendix Q.2, Claim 1 (Readings of the signed thresholds). Under the standing
assumptions of Theorem 15.4 in CommonBox, x* is a maximizing vertex and x a nearest
optimal integral point of label r. For a = x − x* and every reading ρ, the values
ρvʲ have the weak sign of ρa and their absolute values sum to at most ⌈|ρa|⌉.
When ρa vanishes, every ρvʲ vanishes. -/
theorem signedThresholdReadings {n m q g ν : ℕ} {G : Type} [AddCommGroup G] [Fintype G]
    (R : Readings n m) (c : Fin n → ℤ) (ψ : (Fin n → ℤ) → G) (r : G)
    (xStar : Fin n → ℝ) (x : Fin n → ℤ) (h : CommonBox q g ν R c ψ r xStar x) :
    let a := intVec ℝ x - xStar
    let v := signedThreshold a
    ∀ ρ : Fin n → ℤ, IsReading ρ →
      (∀ j ∈ levels a, (0 ≤ intVec ℝ ρ ⬝ᵥ a → 0 ≤ ρ ⬝ᵥ v j) ∧
        (intVec ℝ ρ ⬝ᵥ a ≤ 0 → ρ ⬝ᵥ v j ≤ 0)) ∧
      (∑ j ∈ levels a, |ρ ⬝ᵥ v j|) ≤ ⌈|intVec ℝ ρ ⬝ᵥ a|⌉ := by
  sorry

/-- Appendix Q.2, Claim 2 (Feasibility after subtracting a subset sum). Under the
standing assumptions of the proof of Theorem 15.4 in CommonBox, take x nearest to
the maximizing vertex x* among integral optima of label r. Subtracting the signed
thresholds of x − x* at any subset of levels leaves an integral point of 𝒬.
The label may change. -/
theorem subtractSignedThresholds {n m q g ν : ℕ} {G : Type} [AddCommGroup G] [Fintype G]
    (R : Readings n m) (c : Fin n → ℤ) (ψ : (Fin n → ℤ) → G) (r : G)
    (xStar : Fin n → ℝ) (x : Fin n → ℤ) (h : CommonBox q g ν R c ψ r xStar x) :
    let a := intVec ℝ x - xStar
    let v := signedThreshold a
    ∀ J ⊆ levels a, intVec ℝ (x - ∑ j ∈ J, v j) ∈ R.Q := by
  sorry

/-! ## Appendix Q.6. Coupling requests on an arm of the central bag -/

namespace StableBoxApp

variable {n m b l : ℕ} {G : Type} [AddCommGroup G]

section

variable (S : SignedSumTree n b l) (j : Fin l) (s : Bool)

/-- Appendix Q.6, “The tree”. Cutting edge j gives a parent side (`false`) and a child side
(`true`). On either side, `.inl e` indexes a real element and `.inr ⟨⟨k, hk⟩, i⟩` indexes
trace entry i of an incident edge k, including the boundary edge j. -/
abbrev Side.Vector := S.Coordinates (S.subtree j s) → ℤ

/-- Appendix Q.6, “The tree”. A choice belongs to the coupled lattice of the side.
Only the real coordinates `.inl e` must be binary. Trace entries may have magnitude above one. -/
def Side.Choice (x : Side.Vector S j s) : Prop :=
  S.Coupled (S.subtree j s) x ∧ StableBox.Binary (fun e ↦ x (.inl e))

/-- Appendix Q.6, “The tree”. Both sides use the same trace coordinates at separator j. -/
abbrev Side.Trace := Fin (S.size j) → ℤ

/-- Appendix Q.6, “The tree”. At a triple, `SignedSumTree.edgeTrace` takes cyclic differences
of the raw values in `SumTree.trace`. The boundary entry `.inr ⟨⟨j, hj⟩, i⟩` stores the local trace.
Keep the parent trace (side 1) and multiply the child trace (side 2) by the matching sign. -/
def Side.trace (x : Side.Vector S j s) : Side.Trace S j :=
  have hj : S.tree.parent j ∈ S.subtree j s ∨ S.tree.child j ∈ S.subtree j s := by
    cases s
    · exact Or.inl (S.tree.outside j)
    · exact Or.inr (S.tree.inside j)
  fun i ↦ (if s then S.sign j i else 1) * x (.inr ⟨⟨j, hj⟩, i⟩)

/-- Appendix Q.6, “The tree”. A root is a signed unit on a singleton or a transfer
between two distinct indices on a triple. The empty separator has no roots. -/
def IsRoot {d : ℕ} (t : Fin d → ℤ) : Prop :=
  (d = 1 ∧ ∃ i ε, t = signedUnit i ε) ∨
  (d = 3 ∧ ∃ i j, i ≠ j ∧ t = signedUnit i 1 - signedUnit j 1)

/-- Appendix Q.6, “Pairs on a side”. Only the real elements of a side contribute to its label. -/
def Side.label (γ : Fin n → G) (x : Side.Vector S j s) : G :=
  ∑ e : S.shore j s, x (.inl e) • γ e.val

end

open GainGraphs (GainMultidigraph)

/-- Appendix Q.6, “A central bag”. Theorem 13.4(ii) supplies a bound m₀ for groups of order at
most g. After deleting at most m₀ vertices, packing labels form the subgroup generated by
the surviving cycle labels. -/
def PackingDeletionBound (g m₀ : ℕ) : Prop :=
  ∀ {H : Type} [AddCommGroup H] [Fintype H], Fintype.card H ≤ g →
    ∀ {V E : Type} [Fintype V] [Fintype E] (Γ : GainMultidigraph V E H),
      SignedCycles.PackingEquality Γ m₀

/-- Appendix Q.6, “A central bag”. The bound J₀ on the number of high requests in rule (b). -/
def requestBound (g m₀ : ℕ) : ℕ := max (3 * g) (6 * (m₀ + 1))

/-- Appendix Q.6, “A central bag”. Edge j points away from `side j` and towards `!side j`.
No edge leaves the sink bag. -/
structure CentralBag (n b l : ℕ) where
  S : SignedSumTree n b l
  side : Fin l → Bool
  sink : Fin b
  inward : ∀ j, endpoint S.tree j (side j) ≠ sink

namespace CentralBag

variable (C : CentralBag n b l)

/-- Appendix Q.6, “A central bag”. Integer values on the real elements and incident traces of
`C.side j`, the side that `j` points away from. If `j` points into the sink, this side is an arm. -/
abbrev Vector (j : Fin l) := Side.Vector C.S j (C.side j)

/-- Appendix Q.6, “A central bag”. The side that `j` points away from and its opposite share the
trace coordinates of `SignedSumTree.edgeTrace` (cyclic differences on a triangle). -/
abbrev Trace (j : Fin l) := Side.Trace C.S j

/-- Appendix Q.6, “A central bag”. A choice lies in the coupled lattice of `C.side j`, the side
that `j` points away from. Only the real coordinates must be binary. -/
def Choice (j : Fin l) (x : C.Vector j) : Prop := Side.Choice C.S j (C.side j) x

/-- Appendix Q.6, “A central bag”. Express the boundary trace of `C.side j` in the parent
convention. If `j` points away from the child side, multiply each entry by its matching sign. -/
def trace (j : Fin l) (x : C.Vector j) : C.Trace j := Side.trace C.S j (C.side j) x

/-- Appendix Q.6, “A central bag”. Sum the labels `γ` of real elements on the side that `j` points
away from, weighted by their coordinates in `x`. Traces contribute no label. -/
def label (γ : Fin n → G) (j : Fin l) (x : C.Vector j) : G := Side.label C.S j (C.side j) γ x

/-- Appendix Q.6, “A central bag”. A root t is high if a word has trace n₀t at edge j.
The word is the nonzero binary vector on the real elements of the whole tree (Section 17).
In `.inr ⟨⟨j, Or.inl (Set.mem_univ _)⟩, i⟩`, the proof places the parent in the whole tree,
so entry i of edge j already uses the parent convention. -/
def High (n₀ : ℕ) (j : Fin l) (t : C.Trace j) : Prop :=
  IsRoot t ∧ ∃ x : C.S.Coordinates Set.univ → ℤ, C.S.Coupled Set.univ x ∧
    StableBox.Binary (fun e ↦ x (.inl e)) ∧ (fun e ↦ x (.inl e)) ≠ 0 ∧
    (fun i ↦ x (.inr ⟨⟨j, Or.inl (Set.mem_univ _)⟩, i⟩)) = n₀ • t

/-- Appendix Q.6, “A central bag”. The lattice of integer combinations of high roots at j. -/
def highLattice (n₀ : ℕ) (j : Fin l) : AddSubgroup (C.Trace j) :=
  AddSubgroup.closure {t | C.High n₀ j t}

/-- Appendix Q.6, “A central bag”. For each edge j, one homomorphism gives the labels of
all choices on `C.side j` whose traces lie in the lattice generated by the high roots.
These hypotheses suffice for both coupling rules, independently of how the sink was found. -/
structure Valid [Fintype G] (T : Matrix (Fin m) (Fin n) ℤ) (γ : Fin n → G) (m₀ n₀ : ℕ) :
    Prop where
  tu : TU T
  tree : C.S.Valid T
  order : 2 ≤ Fintype.card G
  deletion : PackingDeletionBound (Fintype.card G) m₀
  large : 4 * (requestBound (Fintype.card G) m₀ + 2) < n₀
  linear : ∀ j, ∃ f : C.highLattice n₀ j →+ G, ∀ x, C.Choice j x →
    ∀ ht : C.trace j x ∈ C.highLattice n₀ j, C.label γ j x = f ⟨C.trace j x, ht⟩

/-- Appendix Q.6, “A central bag”. Edge j indexes an arm when it points into the sink.
The arm is the branch selected by `C.side j`. -/
def IsArm (j : Fin l) : Prop := endpoint C.S.tree j (!C.side j) = C.sink

/-- Appendix Q.6, “A central bag”. The menu lists the available labels at zero or one root.
Linearity forces the menu at zero to consist of zero alone. -/
def menu (γ : Fin n → G) (j : Fin l) (t : C.Trace j) : Set G :=
  {a | (t = 0 ∨ IsRoot t) ∧ ∃ x, C.Choice j x ∧ C.trace j x = t ∧ C.label γ j x = a}

end CentralBag

end StableBoxApp

/-- Appendix Q.6, coupling rule (a). Any finite family of requests on one arm
whose traces sum to zero or one root gives a request with the summed label.
Nonempty menus at opposite roots are singletons with opposite labels. -/
theorem coupleArmMenus {n m b l m₀ n₀ : ℕ} {G : Type} [AddCommGroup G] [Fintype G]
    (T : Matrix (Fin m) (Fin n) ℤ) (γ : Fin n → G) (C : CentralBag n b l)
    (h : C.Valid T γ m₀ n₀) (j : Fin l) (hj : C.IsArm j) :
    (∀ (k : ℕ) (t : Fin k → C.Trace j) (a : Fin k → G), (∀ i, a i ∈ C.menu γ j (t i)) →
      ((∑ i, t i) = 0 ∨ IsRoot (∑ i, t i)) → (∑ i, a i) ∈ C.menu γ j (∑ i, t i)) ∧
    ∀ t : C.Trace j, IsRoot t → (C.menu γ j t).Nonempty → (C.menu γ j (-t)).Nonempty →
      ∃ a : G, C.menu γ j t = {a} ∧ C.menu γ j (-t) = {-a} := by
  sorry

/-- Appendix Q.6, coupling rule (b). One arm choice realizes one arbitrary request and up to
J₀ high requests, possibly repeated. Its trace is the sum of the requested traces and its
label is the sum of the requested labels. The trace need not be zero or a root. -/
theorem coupleHighRequests {n m b l m₀ n₀ k : ℕ} {G : Type} [AddCommGroup G] [Fintype G]
    (T : Matrix (Fin m) (Fin n) ℤ) (γ : Fin n → G) (C : CentralBag n b l)
    (h : C.Valid T γ m₀ n₀) (j : Fin l) (hj : C.IsArm j)
    (t : C.Trace j) (a : G) (ha : a ∈ C.menu γ j t)
    (hk : k ≤ requestBound (Fintype.card G) m₀)
    (u : Fin k → C.Trace j) (c : Fin k → G)
    (hu : ∀ i, C.High n₀ j (u i)) (hc : ∀ i, c i ∈ C.menu γ j (u i)) :
    ∃ x : C.Vector j, C.Choice j x ∧ C.trace j x = t + ∑ i, u i ∧
      C.label γ j x = a + ∑ i, c i := by
  sorry

end GroupOptimization.DeltaModularIP
