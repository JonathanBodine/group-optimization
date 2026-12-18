import Mathlib
import Challenges.Model
import Challenges.GroupConstrainedIP.Minimizer
import Challenges.GroupConstrainedIP.Lemmas.TableData
import Challenges.GroupConstrainedIP.Lemmas.LinearData

noncomputable section

namespace GroupOptimization.GroupConstrainedIP

open Polyhedra Matrix IP GroupSFM GroupSFM.Machine
open scoped Classical

open Ports ResiduePatterns

variable {G : Type} [AddCommGroup G] [Fintype G] {n e k : ℕ}

/-- Lemma 4.2 (i). A list of conformal unit transfers or zeros with sum z.
Part (i) compares the nonzero terms up to permutation. -/
def Transfers (z : Triple) (l : List Triple) :=
  l.sum = z ∧ ∀ v ∈ l, v ∈ UnitTransferOrZero ∧ ConformalTo v z

/-- Lemma 4.2 (iii). On W any affine function extends to triples by ignoring one coordinate. -/
def AffineTrace {H : Type} [AddCommGroup H] (f : Triple → H) :=
  ∃ (g : Triple →+ H) (b : H), ∀ q ∈ W, f q = g q + b

/-- Lemma 4.2 (i). The difference of the traces determines the nonzero transfers
up to permutation. They all increase or all decrease a common coordinate. -/
def UniqueTransfers (C : Table G) :=
  ∀ q h c r g d, C.offers q h c → C.offers r g d →
    ∀ l l', Transfers (r-q) l → Transfers (r-q) l' →
      let nz := fun x : List Triple ↦ x.filter (· != 0)
      (nz l).Perm (nz l') ∧ ∃ i : Fin 3, ∃ s : ℤ, |s| = 1 ∧ ∀ v ∈ nz l, v i = s

/-- Lemma 4.2 (ii). Interpolate at u and its complementary trace, preserving
the sum of the labels without increasing the total cost in (4.2). -/
def TraceInterpolation (C : Table G) :=
  ∀ q h c r g d, C.offers q h c → C.offers r g d →
    ∀ u ∈ W, q ⊓ r ≤ u → u ≤ q ⊔ r → ∃ a b x y, a+b = h+g ∧
      C.offers u a x ∧ C.offers (q+r-u) b y ∧ x+y ≤ c+d

/-- Lemma 4.2 (iii). Restricting the trace to a box, translating it in W and
adding affine functions to the label and cost preserve splitting. -/
def PreservesSplitting (C : Table G) :=
  ∀ (l u z : Triple) (α : Triple → G) (β : Triple → ℚ) (C' : Table G),
    z ∈ W → AffineTrace α → AffineTrace β →
    (∀ q h c, C'.offers q h c ↔ ∃ v, l ≤ v ∧ v ≤ u ∧ q = v+z ∧
      C.offers v (h-α v) (c-β v)) → C'.Splitting

/-- Lemma 4.2 (Splitting and interpolation), parts (i)–(iii). Realizations give splitting,
nonzero transfers are unique up to order, intermediate traces satisfy (4.2), and restriction,
translation and affine changes preserve splitting. -/
theorem splittingAndInterpolation :
    ∀ C : Table G, (TURealizable C → C.Splitting) ∧
      (C.Splitting → UniqueTransfers C ∧ TraceInterpolation C ∧ PreservesSplitting C) := by
  sorry

/-- Definition 4.3. At each table attach injects the increments into the moves.
Each nonzero trace change is matched to an increment of that trace. Each zero-trace
increment has a separate move with no other increment or coordinate change. -/
structure Moves (P : TableGraph G n e k) (mode : Problem n) (φ ψ : Vec ℤ n)
    (X Y : TableAssignment G e k) where
  -- A move a : Fin count changes arcs, potentials and all k traces simultaneously.
  count : ℕ
  dx : Fin count → Vec ℤ e
  dφ : Fin count → Vec ℤ n
  dq : Fin count → Fin k → Triple
  changes : Fin k → Changes G
  -- Position i in table j’s splitting list contributes its step and label to move attach j i.
  attach : ∀ j, Fin (changes j).n ↪ Fin count
  split : ∀ j, Split (P.table j) ⟨X.q j, X.h j, X.c j⟩ ⟨Y.q j, Y.h j, Y.c j⟩ (changes j)
  equal : ∀ j i, dq (attach j i) j = (changes j).step i
  covers : ∀ a j, dq a j ≠ 0 → a ∈ Set.range (attach j)
  -- A zero step can change the label. Its move is reserved for just this position.
  separate : ∀ j i, (changes j).step i = 0 →
    dx (attach j i) = 0 ∧ dφ (attach j i) = 0 ∧ dq (attach j i) = 0 ∧
      ∀ j', attach j i ∈ Set.range (attach j') → j = j'
  -- Replace flow balances by zero. For potentials keep the input anchor.
  homogeneous : ∀ i, Linked P (dφ i) (dx i) (dq i) (Sum.map (fun _ ↦ 0) id mode)
  arc : (∑ i, dx i) = Y.x-X.x ∧ ∀ i, ConformalTo (dx i) (Y.x-X.x) ∧ ∀ a, |dx i a| ≤ 1
  potential : (∑ i, dφ i) = ψ-φ ∧ ∀ i, ConformalTo (dφ i) (ψ-φ) ∧ ∀ a, |dφ i a| ≤ 1
  trace : (∑ i, dq i) = Y.q-X.q

/-- Definition 4.3. Applying a subset of moves adds exactly its summands and matched labels. -/
def Applied {P : TableGraph G n e k} {mode : Problem n} {φ ψ X Y}
    (M : Moves P mode φ ψ X Y) (S : Finset (Fin M.count)) (Z : TableAssignment G e k) :=
  Ordinary P mode (φ + ∑ i ∈ S, M.dφ i) Z ∧ Z.x = X.x + ∑ i ∈ S, M.dx i ∧
  Z.q = X.q + ∑ i ∈ S, M.dq i ∧
  ∀ j, Z.h j = X.h j + ∑ i with M.attach j i ∈ S, (M.changes j).label i

/-- Lemma 4.4 (Pairing transfers with table increments). Applying complementary sets of
moves at X gives two feasible assignments without the label constraint. Their combined
cost is at most cost(X) + cost(X′). If X is optimal, any subset costs at most cost(X′). -/
theorem pairingTransfers :
    ∀ (P : TableGraph G n e k) mode φ ψ X Y, GraphProblem P mode →
      Ordinary P mode φ X → Ordinary P mode ψ Y →
      ∀ (M : Moves P mode φ ψ X Y) S, ∃ U V, Applied M S U ∧ Applied M Sᶜ V ∧
        P.cost U + P.cost V ≤ P.cost X + P.cost Y ∧
        ((∀ θ Z, Ordinary P mode θ Z → P.cost X ≤ P.cost Z) → P.cost U ≤ P.cost Y) := by
  sorry

/-- Lemma 4.5. Coordinate box intersected with the trace lattice. -/
def traceBox (S : Set Triple) :=
  {q ∈ W | ∀ i, (∃ u ∈ S, u i ≤ q i) ∧ ∃ v ∈ S, q i ≤ v i}

/-- Lemma 4.5 (Trace boxes). The domain and all affine-tilted minimizers fill their boxes.
Each coordinate width of the domain is at most its cardinality minus one. -/
theorem traceBoxes :
    ∀ C : Table G, C.Splitting →
      (C.domain : Set Triple) = traceBox C.domain ∧
      (∀ q ∈ C.domain, ∀ r ∈ C.domain, ∀ i, (q i - r i).natAbs ≤ C.domain.card - 1) ∧
      ∀ θ : Triple → ℝ, AffineTrace θ →
        let S := {q | q ∈ C.domain ∧ ∀ v ∈ C.domain,
          (traceCost C q : ℝ) - θ q ≤ traceCost C v - θ v}
        S = traceBox S := by
  sorry

/-- Lemma 4.6. The two optional endpoint arrays for a family of intervals. -/
structure Bounds (ι : Type) where
  lo : ι → Option ℤ
  hi : ι → Option ℤ

/-- Lemma 4.6. Additional intervals for trace coordinates and potentials use
separate arrays of lower and upper endpoints, as in Appendix J. -/
def Bounds.input {r : ℕ} (B : Bounds (Fin r)) : Value := .pair (.ends B.lo) (.ends B.hi)

/-- Lemma 4.6. The same integral intervals apply to integral points and LP averages. -/
def Bounds.holds {ι : Type} (B : Bounds ι) (x : ι → ℝ) :=
  RealIntervals B.lo B.hi x

/-- Section 4.3. A point before enforcing the linking equations. The table variables give
the mean trace and expected cost of a probability distribution over the restricted domain. -/
structure RelaxationPoint (n e k : ℕ) where
  x : Vec ℝ e
  φ : Vec ℝ n
  q : Fin k → Vec ℝ 3
  price : Vec ℝ k

/-- Section 4.3. P includes arc or difference bounds and, for potentials, the anchor. -/
def ProductDomain (P : TableGraph G n e k) (mode : Problem n) (B : Bounds (Fin n))
    (J : Fin k → Bounds (Fin 3)) (z : RelaxationPoint n e k) :=
  intVec ℝ P.lo ≤ z.x ∧ z.x ≤ intVec ℝ P.hi ∧
  (match mode with
   | .inl _ => z.φ = 0
   | .inr a => z.φ a = 0 ∧ B.holds z.φ ∧ ∀ i, z.x i = z.φ (P.D.head i) - z.φ (P.D.tail i)) ∧
  ∀ j, (z.q j, z.price j) ∈ convexHull ℝ
    ((fun q ↦ (intVec ℝ q, (traceCost (P.table j) q : ℝ))) ''
      {q | q ∈ (P.table j).domain ∧ (J j).holds (intVec ℝ q)})

/-- Section 4.3. Prices on balances or terminal differences. Only the relevant array is used. -/
abbrev Prices (n k : ℕ) := Vec ℝ n × (Fin k → Vec ℝ 3)

/-- Equation (4.3). Lagrangian with the multiplier of b − Dy − ∑ Dⱼqⱼ. -/
def tilted (P : TableGraph G n e k) (mode : Problem n) (π : Prices n k)
    (z : RelaxationPoint n e k) : ℝ :=
  ratVec ℝ P.price.val ⬝ᵥ z.x + (∑ j, z.price j) +
  match mode with
  | .inl b => π.1 ⬝ᵥ intVec ℝ b -
      (∑ i, (π.1 (P.D.tail i) - π.1 (P.D.head i)) * z.x i) -
      ∑ j, ∑ a, π.1 (P.terminals j a) * z.q j a
  | .inr _ => ∑ j, ∑ a, π.2 j a *
      (z.φ (P.terminals j (a-1)) - z.φ (P.terminals j a) - z.q j a)

/-- Section 4.3. Equality of a linked primal cost with the dual lower bound. Testing all
multipliers for zero correction expresses exactly the linking equations. -/
def PrimalDual (P : TableGraph G n e k) (mode : Problem n) (B : Bounds (Fin n))
    (J : Fin k → Bounds (Fin 3)) (z : RelaxationPoint n e k) (π : Prices n k) :=
  ProductDomain P mode B J z ∧ (∀ σ, tilted P mode σ z = tilted P mode 0 z) ∧
    ∀ w, ProductDomain P mode B J w → tilted P mode 0 z ≤ tilted P mode π w

/-- Lemma 4.6. Extra intervals imposed on integral assignments. -/
def Restricted (P : TableGraph G n e k) (mode : Problem n) (B : Bounds (Fin n))
    (J : Fin k → Bounds (Fin 3)) (φ : Vec ℤ n) (X : TableAssignment G e k) :=
  Ordinary P mode φ X ∧ (mode.isRight → B.holds (intVec ℝ φ)) ∧
    ∀ j, (J j).holds (intVec ℝ (X.q j))

/-- Lemma 4.6. The input contains the graph, trace intervals and prescribed balances. -/
def flowInput (g : Fin (Fintype.card G) ≃ G) (P : TableGraph G n e k)
    (J : Fin k → Bounds (Fin 3)) (b : Vec ℤ n) : Value :=
  .pair (P.input g) (.pair (.vec k fun j ↦ (J j).input) (.integerVector b))

/-- Lemma 4.6. For potentials the last fields are the anchor and the vertex bounds. -/
def potentialInput (g : Fin (Fintype.card G) ≃ G) (P : TableGraph G n e k)
    (J : Fin k → Bounds (Fin 3)) (a : Fin n) (B : Bounds (Fin n)) : Value :=
  .pair (P.input g) (.pair (.vec k fun j ↦ (J j).input) (.pair (.idx a.val) B.input))

/-- Lemma 4.6. The first bit says whether the price is zero. In that case the unused
field is a bit, so even the empty graph needs no rational register. Otherwise the
payload gives the explicit fractions for the scalar or vector. -/
def priceReply {r : ℕ} (u : Fractions r) : Value :=
  if u.val = 0 then .pair (.bit true) (.bit false) else .pair (.bit false) (.fractions u)

/-- Lemma 4.6. Send only multipliers of the linking equations in use. The flow assignment
lists the arc counts. The potential assignment omits its fixed zero at the anchor. -/
def ordinaryOutput (g : Fin (Fintype.card G) ≃ G) (mode : Problem n)
    (φ : Vec ℤ n) (X : TableAssignment G e k) (c : Fractions 1)
    (u : Fractions n) (v : Fin k → Fractions 3) : Value :=
  match mode with
  | .inl _ => .pair (tableOutput g X.x X) (.pair (priceReply c) (priceReply u))
  | .inr a =>
    -- Reinsert zero at the input anchor a to obtain the whole potential.
    let y := (List.ofFn φ).eraseIdx a.val
    .pair (tableOutput g y.get X) (.pair (priceReply c) (.vec k fun j ↦ priceReply (v j)))

/-- Lemma 4.6. A successful assignment attains the dual bound and remains optimal
under any choice of minimizing labels. Only the relevant component of π enters tilted. -/
def OrdinaryReply (g : Fin (Fintype.card G) ≃ G) (P : TableGraph G n e k)
    (mode : Problem n) (B : Bounds (Fin n)) (J : Fin k → Bounds (Fin 3)) (out : Value) :=
  let F := Restricted P mode B J
  (out = noResult ∧ ¬∃ φ X, F φ X) ∨
    ∃ φ X, ∃ (c : Fractions 1) (u : Fractions n) (v : Fin k → Fractions 3),
      F φ X ∧ c.val 0 = P.cost X ∧ out = withResult (ordinaryOutput g mode φ X c u v) ∧
      PrimalDual P mode B J
        ⟨intVec ℝ X.x, intVec ℝ φ, fun j ↦ intVec ℝ (X.q j), ratVec ℝ X.c⟩
        (ratVec ℝ u.val, fun j ↦ ratVec ℝ (v j).val) ∧
      (∀ ψ Y, F ψ Y → P.cost X ≤ P.cost Y) ∧
      ∀ Y, F φ Y → Y.x = X.x → Y.q = X.q →
        (∀ j, Y.c j = traceCost (P.table j) (X.q j)) → P.cost Y = P.cost X

/-- Lemma 4.6 (Optimization without a label constraint). For flows and potentials,
return an integral optimum, its cost and the optimal balance or trace multipliers.
Any minimizing labels at the selected traces work. The flow problem has no vertex bounds.
Both programs use degrees computable from the order and a common coefficient for each G. -/
theorem optimizationWithoutLabel :
    ∃ (flow potential : ICode) (time bits : ℕ → ℕ), Computable time ∧ Computable bits ∧
    ∀ (G : Type) [AddCommGroup G] [Fintype G], ∃ C : ℕ,
      let d := time (Fintype.card G)
      let f := bits (Fintype.card G)
      ∀ {n e k : ℕ} (g : Fin (Fintype.card G) ≃ G) (P : TableGraph G n e k)
        (J : Fin k → Bounds (Fin 3)), P.Valid →
        (∀ b, Runs flow d f P.dimensions (flowInput g P J b)
          (OrdinaryReply g P (.inl b) ⟨fun _ ↦ none, fun _ ↦ none⟩ J) C) ∧
        (P.D.Connected → ∀ a B, Runs potential d f P.dimensions (potentialInput g P J a B)
          (OrdinaryReply g P (.inr a) B J) C) := by
  sorry

/-- Claim 4.A. The integral objective uses the minimum cost at each chosen trace,
independently of the labels witnessing membership in the domain. -/
def integralCost (P : TableGraph G n e k) (X : TableAssignment G e k) : ℝ :=
  ((evaluate P.price.val X.x + ∑ j, traceCost (P.table j) (X.q j) : ℚ) : ℝ)

/-- Claim 4.A. Test the tightened arc or difference, potential and trace intervals. -/
def Tight (U : Bounds (Fin e)) (V : Bounds (Fin n)) (W' : Fin k → Bounds (Fin 3))
    (x : Vec ℝ e) (φ : Vec ℝ n) (q : Fin k → Vec ℝ 3) :=
  U.holds x ∧ V.holds φ ∧ ∀ j, (W' j).holds (q j)

/-- Claim 4.A. Apply all three tests to an integral assignment. -/
def TightIntegral (U : Bounds (Fin e)) (V : Bounds (Fin n)) (W' : Fin k → Bounds (Fin 3))
    (φ : Vec ℤ n) (X : TableAssignment G e k) :=
  Tight U V W' (intVec ℝ X.x) (intVec ℝ φ) (fun j ↦ intVec ℝ (X.q j))

/-- Section 4.3. Restrict Ω to the supplied trace intervals before minimizing. -/
def restrictedDomain (T : Table G) (J : Bounds (Fin 3)) : Set Triple :=
  {q | q ∈ T.domain ∧ J.holds (intVec ℝ q)}

/-- Equation (4.3). The minimizing domain Ωⱼ* consists of the restricted traces
minimizing fⱼ(q) − πᵀDⱼq. The two modes use different linking equations. -/
def tiltedDomain (P : TableGraph G n e k) (mode : Problem n)
    (J : Fin k → Bounds (Fin 3)) (π : Prices n k) (j : Fin k) : Set Triple :=
  let price := match mode with
    | .inl _ => fun i ↦ π.1 (P.terminals j i)
    | .inr _ => π.2 j
  let cost := fun q ↦ (traceCost (P.table j) q : ℝ) - price ⬝ᵥ intVec ℝ q
  {q | IsMinOn cost (restrictedDomain (P.table j) (J j)) q ∧
    q ∈ restrictedDomain (P.table j) (J j)}

/-- Claim 4.A and (4.3). The zero-sum integer points of each refined trace box
are exactly the minimizers Ωⱼ* of the tilted cost in the restricted table. -/
def TiltedTraceBoxes (P : TableGraph G n e k) (mode : Problem n) (J : Fin k → Bounds (Fin 3))
    (π : Prices n k) (W' : Fin k → Bounds (Fin 3)) :=
  ∀ j, ∀ q ∈ W, ((W' j).holds (intVec ℝ q) ↔ q ∈ tiltedDomain P mode J π j)

/-- Claim 4.A. Among restricted integral assignments, the refined intervals
select exactly those attaining the LP value at z. -/
def IntegralOptima (P : TableGraph G n e k) (mode : Problem n) (B : Bounds (Fin n))
    (J : Fin k → Bounds (Fin 3)) (z : RelaxationPoint n e k)
    (U : Bounds (Fin e)) (V : Bounds (Fin n)) (W' : Fin k → Bounds (Fin 3)) :=
  ∀ φ X, Restricted P mode B J φ X →
    (integralCost P X = tilted P mode 0 z ↔ TightIntegral U V W' φ X)

/-- Claim 4.A. Tighten the intervals while keeping the given optimum z.
The new boxes describe both the tilted traces and the integral LP optima. -/
def SelectsOptima (P : TableGraph G n e k) (mode : Problem n) (B : Bounds (Fin n))
    (J : Fin k → Bounds (Fin 3)) (z : RelaxationPoint n e k) (π : Prices n k)
    (U : Bounds (Fin e)) (V : Bounds (Fin n)) (W' : Fin k → Bounds (Fin 3)) :=
  Tight U V W' z.x z.φ z.q ∧
  (∀ x, U.holds x → intVec ℝ P.lo ≤ x ∧ x ≤ intVec ℝ P.hi) ∧
  (mode.isRight → ∀ φ, V.holds φ → B.holds φ) ∧
  (∀ j q, (W' j).holds q → (J j).holds q) ∧
  TiltedTraceBoxes P mode J π W' ∧
  IntegralOptima P mode B J z U V W'

/-- Claim 4.A. Explicit rational primal data (including expected costs) and linking
multipliers. Computing any further interval multipliers is charged to the program. -/
structure RationalPair (n e k : ℕ) where
  x : Fractions e
  φ : Fractions n
  mean : Fin k → Fractions 3
  price : Fractions k
  balance : Fractions n
  terminal : Fin k → Fractions 3

/-- Claim 4.A. View the represented LP point in the real relaxation. -/
def RationalPair.point (a : RationalPair n e k) : RelaxationPoint n e k :=
  ⟨ratVec ℝ a.x.val, ratVec ℝ a.φ.val, fun j ↦ ratVec ℝ (a.mean j).val, ratVec ℝ a.price.val⟩

/-- Claim 4.A. The flow and potential multipliers occupy separate arrays. -/
def RationalPair.prices (a : RationalPair n e k) : Prices n k :=
  (ratVec ℝ a.balance.val, fun j ↦ ratVec ℝ (a.terminal j).val)

/-- Claim 4.A. The mode bit distinguishes the two inputs of Lemma 4.6. The remaining
fields are the primal arrays and the prices in the order of RationalPair. -/
def tighteningInput (g : Fin (Fintype.card G) ≃ G) (P : TableGraph G n e k)
    (mode : Problem n) (B : Bounds (Fin n)) (J : Fin k → Bounds (Fin 3))
    (a : RationalPair n e k) : Value :=
  let problem := match mode with
    | .inl b => Value.pair (.bit false) (flowInput g P J b)
    | .inr v => Value.pair (.bit true) (potentialInput g P J v B)
  let primal := Value.pair (.fractions a.x) (.pair (.fractions a.φ)
    (.pair (.vec k fun j ↦ .fractions (a.mean j)) (.fractions a.price)))
  .pair problem (.pair primal (.pair (.fractions a.balance)
    (.vec k fun j ↦ .fractions (a.terminal j))))

/-- Claim 4.A. Return the actual intersections with the original intervals. Flows have
no extra potential constraints. Each output contains both arrays of integral endpoints. -/
def RefinedIntervals (P : TableGraph G n e k) (mode : Problem n) (B : Bounds (Fin n))
    (J : Fin k → Bounds (Fin 3)) (z : RelaxationPoint n e k) (π : Prices n k) (out : Value) :=
  ∃ (U : Bounds (Fin e)) (V : Bounds (Fin n)) (W' : Fin k → Bounds (Fin 3)),
    out = .pair U.input (.pair V.input (.vec k fun j ↦ (W' j).input)) ∧
    SelectsOptima P mode B J z π U V W'

/-- Claim 4.A (Intervals from the dual). In the proof of Lemma 4.6 assume restricted
domains and an optimal primal-dual pair. The tightened bounds select exactly the integral
assignments of LP value. Construct these intervals in strongly polynomial time from
rational LP data, retaining the given optimum and its mean traces. The trace boxes
select precisely the tilted minimizers on W, as needed by the second LP. The degrees are
computable from the group order and the coefficient may depend on the group. -/
theorem intervalsFromDual :
    (∀ (P : TableGraph G n e k) mode B J z π, GraphProblem P mode → PrimalDual P mode B J z π →
      ∃ U V W', SelectsOptima P mode B J z π U V W') ∧
    ∃ (q : ICode) (time bits : ℕ → ℕ), Computable time ∧ Computable bits ∧
    ∀ (H : Type) [AddCommGroup H] [Fintype H], ∃ C : ℕ,
      let d := time (Fintype.card H)
      let f := bits (Fintype.card H)
      ∀ {n e k : ℕ} (g : Fin (Fintype.card H) ≃ H) (P : TableGraph H n e k)
        mode B J (a : RationalPair n e k), GraphProblem P mode →
        PrimalDual P mode B J a.point a.prices →
        Runs q d f P.dimensions (tighteningInput g P mode B J a)
          (RefinedIntervals P mode B J a.point a.prices) C := by
  sorry

end GroupOptimization.GroupConstrainedIP
