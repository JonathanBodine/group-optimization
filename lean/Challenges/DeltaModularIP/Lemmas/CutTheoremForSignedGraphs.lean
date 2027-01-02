module

public import Challenges.DeltaModularIP.SignedGraphs
public import Challenges.DeltaModularIP.Shared.PortWalks

/-!
# Appendix I. Proof of the cut theorem for signed graphs

We keep edge and port identities throughout. A leaf is indexed by its port, and
deletions retain the original names of the surviving objects and indeterminates.
-/

@[expose] public section

noncomputable section

namespace GroupOptimization.DeltaModularIP.Cut

open Matrix Module
open scoped Classical

variable {V E R G I J K : Type}

/-- Appendix I. The common constant c = 4|G|². -/
def c (G : Type) [Fintype G] : ℕ := 4 * Fintype.card G ^ 2

/-- Section I.1. A walk traverses an object at each occurrence of one of its nodes. -/
def Traverses (w : List (Node E R)) (o : Object E R) : Prop := ∃ x ∈ w, x.1 = o

/-- Section I.1. A port walk turns at {x,y} in one of the two possible orders. -/
def Turns (w : List (Node E R)) (x y : Node E R) : Prop :=
  [x, mate y] <:+: w ∨ [y, mate x] <:+: w

/-- Section I.1. Object nodes and signed states in the walk digraph. -/
abbrev WalkVertex (V E R : Type) := Node E R ⊕ (V × ℤˣ)

/-- Section I.1. The involution on vertices of the walk digraph. -/
def starVertex : WalkVertex V E R → WalkVertex V E R
  | .inl x => .inl (mate x)
  | .inr s => .inr (SignedGraph.mate s)

/-- Section I.1. Mate-reversal π*. -/
def reverseWalk (π : List (WalkVertex V E R)) := π.reverse.map starVertex

/-- Section I.1. The sources are the port ends. -/
def Source (ν : WalkVertex V E R) : Prop := ∃ f, ν = .inl (mate (leaf f))

/-- Section I.1. The sinks are the port leaves. -/
def Sink (ν : WalkVertex V E R) : Prop := ∃ f, ν = .inl (leaf f)

/-- Section I.1. A walk starts at a source. -/
def FromSource (π : List (WalkVertex V E R)) : Prop := ∃ ν, Source ν ∧ π.head? = some ν

/-- Section I.1. Object nodes appearing on a directed walk, with the states omitted. -/
def nodes (π : List (WalkVertex V E R)) : Set (Node E R) := {x | .inl x ∈ π}

/-- Section I.1. X(π) consists of the vertices with a state on π. -/
def visited (π : List (WalkVertex V E R)) : Set V := {v | ∃ s, .inr (v, s) ∈ π}

/-- Section I.1. Vertices retained after deleting objects O and states over X. -/
def Retained (O : Set (Object E R)) (X : Set V) : WalkVertex V E R → Prop
  | .inl x => x.1 ∉ O
  | .inr s => s.1 ∉ X

namespace PortGraph

variable (H : PortGraph V E R G)

/-- Section I.1. Build the arcs from the ends of the remaining objects. -/
def arcAfter (O : Set (Object E R)) (ν ν' : WalkVertex V E R) : Prop :=
  ∃ x, IsEnd x ∧ x.1 ∉ O ∧
    ((ν = .inl x ∧ ν' = .inr (H.vertex x, -H.sign x)) ∨
     (ν = .inr (H.vertex x, H.sign x) ∧ ν' = .inl (mate x)))

/-- Section I.1. Arcs of Γʷ for H. -/
def Arc := H.arcAfter ∅

/-- Section I.1. A directed walk can have length zero. -/
def Walk (π : List (WalkVertex V E R)) : Prop := π ≠ [] ∧ π.IsChain H.Arc

/-- Section I.1. A directed walk from a source to a sink. -/
def SourceSink (π : List (WalkVertex V E R)) : Prop :=
  H.Walk π ∧ FromSource π ∧ ∃ ν, Sink ν ∧ π.getLast? = some ν

/-- Section I.1. Insert the state at every turn. The last node is a leaf. -/
def directed (w : List (Node E R)) : List (WalkVertex V E R) :=
  w.flatMap fun x ↦ if IsEnd x then [.inl x, .inr (H.vertex x, -H.sign x)] else [.inl x]

/-- Section I.1. A directed walk turns at the transition {x,y} in either direction. -/
def TurnsAt (π : List (WalkVertex V E R)) (x y : Node E R) : Prop :=
  [.inl x, .inr (H.vertex x, -H.sign x), .inl (mate y)] <:+: π ∨
  [.inl y, .inr (H.vertex y, -H.sign y), .inl (mate x)] <:+: π

/-- Section I.1. Reachability from some source. -/
def Reachable (ν : WalkVertex V E R) : Prop :=
  ∃ π, H.Walk π ∧ FromSource π ∧ π.getLast? = some ν

/-- Lemma I.2. The induced graph H[X] contains an unbalanced cycle. -/
def UnbalancedIn (X : Set V) : Prop :=
  ∃ C : H.toSignedGraph.Cycle, C.Unbalanced ∧ Set.range C.vertex ⊆ X

/-- Lemma I.3. A path from X to X' is simple, possibly a single object node. -/
def Path (X X' : Set (Node E R)) (π : List (WalkVertex V E R)) : Prop :=
  H.Walk π ∧ π.Nodup ∧ (∃ x ∈ X, π.head? = some (.inl x)) ∧
    ∃ y ∈ X', π.getLast? = some (.inl y)

/-- Lemmas I.3 and I.11. The paths must be disjoint only on object nodes. -/
def DisjointPaths (X X' : Set (Node E R)) (t : ℕ) : Prop :=
  ∃ π : Fin t → List (WalkVertex V E R), (∀ i, H.Path X X' (π i)) ∧
    Pairwise fun i j ↦ Disjoint (nodes (π i)) (nodes (π j))

end PortGraph

/-! ## I.2. Characters, Pfaffians and rational functions -/

section Algebra

variable [Field K]

/-- Section I.2. Pair the first position with each possible partner in turn,
deleting the partner and alternating signs as it passes the other positions. -/
def pairFirst (weight : I → K) (rest : List I → K) : List I → K
  | [] => 0
  | i :: L => weight i * rest L - pairFirst weight (fun M ↦ rest (i :: M)) L

/-- Section I.2. Signed sum over partitions into pairs, allowing up to n pairs.
An empty list contributes one and an unmatched last position contributes zero. -/
def pairingSum (M : I → I → K) : ℕ → List I → K
  | 0, [] => 1
  | 0, _ :: _ => 0
  | _ + 1, [] => 1
  | n + 1, i :: L => pairFirst (M i) (pairingSum M n) L

/-- Section I.2. The Pfaffian in increasing index order. -/
def Pf [Fintype I] [LinearOrder I] (M : Matrix I I K) : K :=
  pairingSum (fun i j ↦ M i j) (Fintype.card I) (Finset.univ.sort (· ≤ ·))

/-- Lemma I.5. The block with rows in S and columns in T, in the inherited orders. -/
def block (M : Matrix I I K) (S T : Finset I) : Matrix S T K :=
  M.submatrix Subtype.val Subtype.val

/-- Section I.2. The field K(zᵢ : i ∈ I). -/
abbrev Functions (I K : Type) [Field K] := FractionRing (MvPolynomial I K)

/-- Section I.2. The indeterminate zᵢ in the field of rational functions. -/
def z (K : Type) [Field K] (i : I) : Functions I K :=
  algebraMap (MvPolynomial I K) (Functions I K) (MvPolynomial.X i)

/-- Section I.2. Partial derivative of a rational function by the quotient rule. -/
def diff (i : I) (f : Functions I K) : Functions I K :=
  let p := IsFractionRing.num (MvPolynomial I K) f
  let q := (IsFractionRing.den (MvPolynomial I K) f).val
  let incl := algebraMap (MvPolynomial I K) (Functions I K)
  (incl (MvPolynomial.pderiv i p) * incl q - incl p * incl (MvPolynomial.pderiv i q)) /
    incl q ^ 2

/-- Section I.2. Involvement of zᵢ means a nonzero partial derivative. -/
def Involves (f : Functions I K) (i : I) : Prop := diff i f ≠ 0

/-- Section I.2. Substitute zero for the variables in M, leaving the others
in the ambient field, so the result can be compared directly with f. -/
def atZero (M : Set I) : MvPolynomial I K →+* Functions I K :=
  MvPolynomial.eval₂Hom (algebraMap K (Functions I K)) (fun i ↦ if i ∈ M then 0 else z K i)

/-- Section I.2. Membership in 𝔒_M requires a denominator surviving substitution. -/
def RegularAt (M : Set I) (f : Functions I K) : Prop :=
  ∃ p q : MvPolynomial I K, atZero M q ≠ 0 ∧
    f = algebraMap _ (Functions I K) p / algebraMap _ (Functions I K) q

/-- Section I.2. ζ_M on 𝔒_M, computed on the reduced fraction. -/
def ζ (M : Set I) (f : Functions I K) : Functions I K :=
  atZero M (IsFractionRing.num (MvPolynomial I K) f) /
    atZero M (IsFractionRing.den (MvPolynomial I K) f).val

/-- Lemma I.6. Series in the variables in M over the field in the remaining variables. -/
abbrev Series (M : Set I) (K : Type) [Field K] := MvPowerSeries M (Functions ↥(Mᶜ) K)

/-- Lemma I.6. Send each variable to its series variable or to a constant
coefficient according to its membership in M. -/
def asSeries (M : Set I) : MvPolynomial I K →+* Series M K :=
  MvPolynomial.eval₂Hom (MvPowerSeries.C.comp (algebraMap K (Functions ↥(Mᶜ) K)))
    (fun i ↦ if h : i ∈ M then MvPowerSeries.X ⟨i, h⟩ else MvPowerSeries.C (z K ⟨i, h⟩))

/-- Lemmas I.6 and I.10. Expansion of a regular rational function in the variables in M. -/
def expansion (M : Set I) (f : Functions I K) : Series M K :=
  asSeries M (IsFractionRing.num (MvPolynomial I K) f) *
    (asSeries M (IsFractionRing.den (MvPolynomial I K) f).val)⁻¹

/-- Lemma I.6. A variable occurs if some nonzero coefficient has positive degree in it. -/
def Occurs {M : Set I} (s : Series M K) (i : M) : Prop :=
  ∃ n : M →₀ ℕ, MvPowerSeries.coeff n s ≠ 0 ∧ 0 < n i

end Algebra

/-! ## I.3–I.4. The matrices and disjoint paths -/

namespace PortGraph

variable (H : PortGraph V E R G) [AddCommGroup G]

/-- Section I.3. One independent variable for each oriented link of H. -/
abbrev 𝔽 := Functions H.Link ℂ

/-- Section I.3. The entry χ(γ(xy)) z_xy, taken with the opposite sign in
the reverse order. All nonlinks have entry zero. -/
def T (χ : AddChar G ℂ) : Matrix (Node E R) (Node E R) H.𝔽 :=
  let entry := fun a : H.Link ↦ algebraMap ℂ H.𝔽 (χ (H.linkLabel a)) * z ℂ a
  Matrix.of fun x y ↦ if h : H.IsLink x y then entry ⟨(x, y), h⟩
    else if h : H.IsLink y x then -entry ⟨(y, x), h⟩ else 0

variable [Fintype E] [Fintype R]

/-- Section I.3. The leaf part of the inverse matrix, indexed by the ports. -/
def Ψ (χ : AddChar G ℂ) : Matrix R R H.𝔽 := (H.T χ)⁻¹.submatrix leaf leaf

/-- Lemma I.7. Perfect matchings after deleting the leaves of F'. Every
remaining node is covered exactly once and every removed node is uncovered. -/
def Perfect (F' : Set R) (M : Finset H.Link) : Prop :=
  ∀ x : Node E R,
    (M.filter fun a ↦ a.val.1 = x ∨ a.val.2 = x).card = if x ∈ leaf '' F' then 0 else 1

/-- Lemma I.7. Select exactly the objects whose baselines are absent. -/
def selected (M : Finset H.Link) : Finset (Object E R) :=
  Finset.univ.filter fun o ↦ ¬ ∃ a ∈ M, a.val = ((o, false), (o, true))

/-- Lemma I.7. Principal submatrix on the nodes other than the removed leaves. -/
def withoutLeaves (χ : AddChar G ℂ) (F' : Set R) :
    Matrix ↥((leaf (E := E) '' F')ᶜ) ↥((leaf (E := E) '' F')ᶜ) H.𝔽 :=
  (H.T χ).submatrix Subtype.val Subtype.val

/-- Lemma I.8. Pick the j columns supported on A, leaving the other j
supported on B. A zero column may be assigned to either side. -/
def BalancedColumns {j : ℕ} («Π» : Matrix R (Fin (2 * j)) H.𝔽) : Prop :=
  ∃ J : Finset (Fin (2 * j)), J.card = j ∧
    ∀ i f, «Π» f i ≠ 0 → (i ∈ J ↔ f ∈ H.A)

/-- Lemma I.9. The transition variables set to zero when deleting O. -/
def incidentTransitions (O : Set (Object E R)) : Set H.Link :=
  {a | H.Transition a.val.1 a.val.2 ∧ (a.val.1.1 ∈ O ∨ a.val.2.1 ∈ O)}

/-- Lemma I.9 and Proposition I.14. Nodes remaining after object deletion. -/
abbrev Remaining (O : Set (Object E R)) := {x : Node E R // x.1 ∉ O}

/-- Lemma I.9. Tχ(H − O) over the original field via the inclusion of link variables. -/
def TAfter (χ : AddChar G ℂ) (O : Set (Object E R)) : Matrix (Remaining O) (Remaining O) H.𝔽 :=
  (H.T χ).submatrix Subtype.val Subtype.val

/-- Lemma I.9. A surviving leaf, as a node of H − O. -/
def keptLeaf (O : Set (Object E R)) (f : {f : R // Sum.inr f ∉ O}) : Remaining O :=
  ⟨leaf f.val, f.property⟩

/-- Lemma I.9. Leaf submatrix of the inverse for the smaller graph. -/
def ΨAfter (χ : AddChar G ℂ) (O : Set (Object E R)) :=
  (H.TAfter χ O)⁻¹.submatrix (keptLeaf O) (keptLeaf O)

/-- Lemma I.10. All transition links. -/
def transitions : Set H.Link := {a | H.Transition a.val.1 a.val.2}

end PortGraph

/-! ## I.5. A difference of bounded rank -/

/-- Lemma I.12. Rank of the map taking a vector in Y₁ to its functional on Y₂. -/
def restrictedRank [Field K] [Fintype I] [Fintype J] (M : Matrix I J K)
    (Y₁ : Submodule K (I → K)) (Y₂ : Submodule K (J → K)) : ℕ :=
  let form : (I → K) →ₗ[K] (J → K) →ₗ[K] K := Matrix.toLinearMap₂' K M
  finrank K (LinearMap.range (form.compl₁₂ Y₁.subtype Y₂.subtype))

namespace PortGraph

variable (H : PortGraph V E R G) [AddCommGroup G] [Fintype E] [Fintype R]

/-- Equation (I.2). The diagonal block on a list of leaves. -/
def diagonalBlock (L : Set R) : Matrix L L H.𝔽 :=
  (H.Ψ 1).submatrix Subtype.val Subtype.val

/-- Section I.5. Vectors on one list are extended by zero at the other leaves. -/
def extend (L : Set R) (a : L → H.𝔽) : R → H.𝔽 :=
  fun f ↦ if h : f ∈ L then a ⟨f, h⟩ else 0

/-- Section I.5. The form aᵀ Ψχ b, in particular the pair test for opposite lists. -/
def form (χ : AddChar G ℂ) (a b : R → H.𝔽) : H.𝔽 := a ⬝ᵥ H.Ψ χ *ᵥ b

/-- Section I.5. Quadruple test on the list of columns (a,a',b,b'). -/
def quadruple (χ : AddChar G ℂ) (a a' b b' : R → H.𝔽) : H.𝔽 :=
  pairingSum (H.form χ) 4 [a, a', b, b']

/-- Lemma I.13. Neither pairs nor quadruples on these subspaces distinguish 1 from ψ. -/
def FailedTests (ψ : AddChar G ℂ) (YA : Submodule H.𝔽 (H.A → H.𝔽))
    (YB : Submodule H.𝔽 (H.B → H.𝔽)) : Prop :=
  let A := H.extend H.A
  let B := H.extend H.B
  (∀ a ∈ YA, ∀ b ∈ YB, H.form 1 (A a) (B b) = H.form ψ (A a) (B b)) ∧
    ∀ a ∈ YA, ∀ a' ∈ YA, ∀ b ∈ YB, ∀ b' ∈ YB,
      H.quadruple 1 (A a) (A a') (B b) (B b') = H.quadruple ψ (A a) (A a') (B b) (B b')

/-- Proposition I.14. The diagonal matrix S has reciprocal scalings on A and B. -/
def S (ω : ℂˣ) : Matrix R R H.𝔽 :=
  diagonal fun f ↦ algebraMap ℂ H.𝔽 (if f ∈ H.A then ↑ω else ↑ω⁻¹)

/-- Proposition I.14. Difference on the leaf space of H. -/
def Y (ψ : AddChar G ℂ) (ω : ℂˣ) := H.Ψ 1 - H.S ω * H.Ψ ψ * H.S ω

/-- Proposition I.14 and Section I.7. Restrict S and recompute Ψ after deleting O.
The rank is unchanged by viewing the smaller field inside the original field. -/
def YAfter (ψ : AddChar G ℂ) (ω : ℂˣ) (O : Set (Object E R)) :=
  let keep : {f : R // Sum.inr f ∉ O} → R := Subtype.val
  let S' := (H.S ω).submatrix keep keep
  H.ΨAfter 1 O - S' * H.ΨAfter ψ O * S'

end PortGraph

/-! ## I.6. Cutting dependent links -/

/-- Section I.6. Bound on the number of objects deleted for either type of link. -/
def cLink (ξ q : ℕ) : ℕ := 4 * (ξ + q) ^ 2 + 8 * (ξ + q) + 2 + 7 * q

/-- Proposition I.15. The leaf rows of the inverse for the trivial character. -/
def PortGraph.P (H : PortGraph V E R G) [AddCommGroup G] [Fintype E] [Fintype R] :=
  (H.T 1)⁻¹.submatrix leaf id

/-- Proposition I.15. Dependence of two vectors modulo a subspace. -/
def Dependent [Field K] (Ξ : Submodule K (I → K)) (a b : I → K) : Prop :=
  ¬ LinearIndependent K ![Ξ.mkQ a, Ξ.mkQ b]

/-- Proposition I.15. A link {x,y} is bad if P_x and P_y are dependent modulo Ξ before deletion. -/
def PortGraph.Bad (H : PortGraph V E R G) [AddCommGroup G] [Fintype E] [Fintype R]
    (Ξ : Submodule H.𝔽 (R → H.𝔽)) (x y : Node E R) : Prop :=
  Dependent Ξ (H.P.col x) (H.P.col y)

/-- Lemma I.16. Network with nodes I, arcs J, root r and capacities one or infinity. -/
structure Network (I J : Type) where
  r : I
  tail : J → I
  head : J → I
  capacity : J → ℕ∞
  allowed : ∀ e, capacity e = 1 ∨ capacity e = ⊤

namespace Network

variable (D : Network I J)

/-- Section I.6. A source side contains the root and misses all targets. -/
def SourceSide (T F : Set I) : Prop := D.r ∈ F ∧ Disjoint F T

/-- Section I.6. Total capacity of arcs leaving F. -/
def cap [Fintype J] (F : Set I) : ℕ∞ :=
  ∑ e : J, if D.tail e ∈ F ∧ D.head e ∉ F then D.capacity e else 0

/-- Section I.6. The minimum capacity, with empty infimum equal to infinity. -/
def mc [Fintype J] (T : Set I) : ℕ∞ := ⨅ F, ⨅ (_ : D.SourceSide T F), D.cap F

/-- Section I.6. Reachability from the root after removing the arcs in O. -/
def Reaches (O : Set J) (v : I) : Prop :=
  Relation.ReflTransGen (fun x y ↦ ∃ e ∉ O, D.tail e = x ∧ D.head e = y) D.r v

/-- Section I.6. A cut consists of unit arcs and blocks all paths to T. -/
def IsCut (T : Set I) («Σ» : Set J) : Prop :=
  (∀ e ∈ «Σ», D.capacity e = 1) ∧ ∀ v ∈ T, ¬ D.Reaches «Σ» v

/-- Lemma I.16. Sum through b − mc(T₀), empty if the minimum exceeds b. -/
def blockingBound [Fintype J] (T₀ : Set I) (b : ℕ) : ℕ :=
  if D.mc T₀ ≤ b then ∑ j ∈ Finset.range (b - (D.mc T₀).toNat + 1), b ^ (j + 1) else 0

end Network

/-! ## I.7–I.8. Variations of the matrices and mixed objects -/

/-- Lemma I.17. Deletion size b₀ at which rank is to be stable. -/
def b₀ (G : Type) [Fintype G] (q : ℕ) := cLink (4 * c G + 2) q

/-- Section I.7. Alternating outer product of two columns. -/
def wedge [Field K] (a b : I → K) : Matrix I I K := vecMulVec a b - vecMulVec b a

/-- Section I.7. Congruence of forms on ker Y × ker Y. -/
def Congruent [Field K] [Fintype I] (Y M M' : Matrix I I K) : Prop :=
  ∀ u v, Y *ᵥ u = 0 → Y *ᵥ v = 0 → u ⬝ᵥ (M - M') *ᵥ v = 0

/-- Section I.7. A bar denotes the image modulo the column space of Y. -/
abbrev bar [Field K] [Fintype I] (Y : Matrix I I K) := (LinearMap.range Y.mulVecLin).mkQ

/-- Section I.7. Evaluate a matrix over an extension field. -/
def overField (K : Type) [Field K] {F : Type} [Field F] [Algebra F K] (M : Matrix I J F) :=
  M.map (algebraMap F K)

/-- Section I.7. The two columns indexed by the baseline in its orientation.
Positions 0 and 1 denote its first and second nodes respectively. -/
def atObject (P : Matrix I (Node E R) K) (o : Object E R) : Matrix I (Fin 2) K :=
  P.submatrix id ![(o, false), (o, true)]

namespace PortGraph

variable (H : PortGraph V E R G) [AddCommGroup G] [Fintype E] [Fintype R]
  (ψ : AddChar G ℂ) (ω : ℂˣ)

/-- Section I.7. Rescaled leaf rows of the inverse for ψ. -/
def Q := H.S ω * (H.T ψ)⁻¹.submatrix leaf id

/-- Lemma I.19. A derivation over ℂ and the two given factorizations of
the derivatives of T₁ and Tψ into wedges, over the same extension field. -/
structure Variation (K : Type) [Field K] [Algebra ℂ K] [Algebra H.𝔽 K] where
  D : Derivation ℂ K K
  a₁ : Node E R → K
  a₂ : Node E R → K
  a₁' : Node E R → K
  a₂' : Node E R → K
  trivial : (overField K (H.T 1)).map D = wedge a₁ a₂
  twisted : (overField K (H.T ψ)).map D = wedge a₁' a₂'

/-- Lemma I.20. Independence of an object's two columns modulo im Y. -/
def Independent (o : Object E R) : Prop :=
  LinearIndependent H.𝔽 (fun i ↦ bar (H.Y ψ ω) ((atObject H.P o).col i))

/-- Lemma I.20(a). Qₒ − Pₒ Θ has both columns in im Y. -/
def IsTheta (o : Object E R) (Θ : Matrix (Fin 2) (Fin 2) H.𝔽) : Prop :=
  ∀ i, (atObject (H.Q ψ ω) o - atObject H.P o * Θ).col i ∈
    LinearMap.range (H.Y ψ ω).mulVecLin

/-- Lemma I.20. The matrix Θₒ, used only for independent objects. Part (a)
asserts that the chosen matrix exists and is uniquely determined there. -/
def Θ (o : Object E R) : Matrix (Fin 2) (Fin 2) H.𝔽 :=
  if h : ∃ M, H.IsTheta ψ ω o M then h.choose else 0

/-- Lemma I.20(b). The plane 𝒫ₒ generated by the two columns over K modulo im Y. -/
def plane (K : Type) [Field K] [Algebra H.𝔽 K] (o : Object E R) :=
  Submodule.span K (Set.range fun i ↦
    bar (overField K (H.Y ψ ω)) ((overField K (atObject H.P o)).col i))

/-- Lemma I.20(c). The 2|𝓘| projected vectors of the family are jointly independent. -/
def Joint (𝓘 : Set (Object E R)) : Prop :=
  (∀ o ∈ 𝓘, H.Independent ψ ω o) ∧
    LinearIndependent H.𝔽 (fun x : 𝓘 × Bool ↦ bar (H.Y ψ ω) (H.P.col (x.1.val, x.2)))

/-- Section I.7. A mixed object is independent with nondiagonal matrix. -/
def Mixed (o : Object E R) : Prop := H.Independent ψ ω o ∧ ¬ (H.Θ ψ ω o).IsDiag

/-- Lemma I.21. The set Xₒ of vertices at which a transition variable
occurs in at least one entry of Θₒ. -/
def X (o : Object E R) : Set V :=
  {v | ∃ a ∈ H.transitions, H.vertex a.val.1 = v ∧ ∃ i j, Involves (H.Θ ψ ω o i j) a}

/-- Lemma I.21. The sum Ξₒ of the images of Y and Pₒ. -/
def Ξ (o : Object E R) :=
  LinearMap.range (H.Y ψ ω).mulVecLin ⊔ LinearMap.range (atObject H.P o).mulVecLin

end PortGraph

/-! ## Statements -/

open PortGraph

/-- Lemma I.1 (The walk digraph). The incident arcs are forced at object nodes.
Mate-reversal preserves walks, and the source-to-sink walks correspond bijectively
to port walks, respecting traversals, visits, turns and reversal. Deletion gives
induced digraphs, and reachability of both nodes allows continuation to a sink. -/
theorem walkDigraph [Fintype V] [Fintype E] [Fintype R] [AddCommGroup G] [Fintype G]
    (H : PortGraph V E R G) :
    -- (a) Outgoing and incoming arcs, sources, leaves and bipartition.
    (∀ x, IsEnd x → ∀ ν, H.Arc (.inl x) ν ↔ ν = .inr (H.vertex x, -H.sign x)) ∧
    (∀ y ν, H.Arc ν (.inl y) ↔
      IsEnd (mate y) ∧ ν = .inr (H.vertex (mate y), H.sign (mate y))) ∧
    (∀ ν, Sink ν → ∀ ν', ¬ H.Arc ν ν') ∧
    (∀ ν, Source ν → ∀ ν', ¬ H.Arc ν' ν) ∧
    (∀ ν ν', H.Arc ν ν' → (∃ x s, ν = .inl x ∧ ν' = .inr s) ∨
      (∃ x s, ν = .inr s ∧ ν' = .inl x)) ∧
    -- (b) Mate-reversal.
    (∀ ν ν', H.Arc ν ν' ↔ H.Arc (starVertex ν') (starVertex ν)) ∧
    (∀ π, H.Walk π → H.Walk (reverseWalk π)) ∧
    (∀ π, H.SourceSink π → H.SourceSink (reverseWalk π)) ∧
    -- (c) Correspondence and preservation of occurrences.
    Set.BijOn H.directed {w | H.PortWalk w} {π | H.SourceSink π} ∧
    (∀ w, H.PortWalk w →
      (∀ o, Traverses w o ↔ ∃ x ∈ nodes (H.directed w), x.1 = o) ∧
      (∀ v, (∃ x ∈ w, IsEnd x ∧ H.vertex x = v) ↔ v ∈ visited (H.directed w)) ∧
      (∀ x y, H.Transition x y → (Turns w x y ↔ H.TurnsAt (H.directed w) x y)) ∧
      H.PortWalk (w.reverse.map mate) ∧
      H.directed (w.reverse.map mate) = reverseWalk (H.directed w)) ∧
    -- (d) Objects and vertices deleted from the walk digraph.
    (∀ O ν ν', H.arcAfter O ν ν' ↔ H.Arc ν ν' ∧ Retained O ∅ ν ∧ Retained O ∅ ν') ∧
    (∀ X ν ν', H.arcAfter (H.atVertices X) ν ν' ↔
      H.Arc ν ν' ∧ Retained (H.atVertices X) X ν ∧ Retained (H.atVertices X) X ν') ∧
    -- (e) Reachability and extension. The baseline of o runs from (o, false) to (o, true).
    (∀ w, H.PortWalk w →  -- In order, these are the left and right ends or a port's end and leaf.
      (∀ o, Traverses w o → ∀ b, H.Reachable (.inl (o, b))) ∧
      (∀ x y, H.Transition x y → Turns w x y →
        H.Reachable (.inl x) ∧ H.Reachable (.inl y))) ∧
    (∀ o, (∀ b, H.Reachable (.inl (o, b))) →
      ∀ π, H.Walk π → FromSource π → (∃ b, π.getLast? = some (.inl (o, b))) →
        ∃ π', H.SourceSink π' ∧ π <+: π') := by
  sorry

/-- Lemma I.2 (Unbalanced closed walks). Every negative closed walk contains
an unbalanced cycle. Without such a cycle on X the edge signs factor into
vertex signs. An undirected walk to a mate visits states over an unbalanced cycle. -/
theorem unbalancedClosedWalks [Fintype V] [Fintype E] [Fintype R] [AddCommGroup G] [Fintype G]
    (H : PortGraph V E R G) :
    (∀ (ℓ : ℕ) (v : Fin (ℓ + 1) → V) (e : Fin ℓ → E),
      -- For edge e j, j.castSucc and j.succ index the vertices just before and after it.
      v 0 = v (Fin.last ℓ) → (∀ j, H.Joins (e j) (v j.castSucc) (v j.succ)) →
      ∏ j, H.σ (e j) = -1 →
      ∃ C : H.toSignedGraph.Cycle, C.Unbalanced ∧ Set.range C.edge ⊆ Set.range e) ∧
    (∀ X, ¬ H.UnbalancedIn X → ∃ σ₀ : X → ℤˣ,
      ∀ (e : E) (v v' : X), H.Joins e v v' → H.σ e = σ₀ v * σ₀ v') ∧
    (∀ (ν : WalkVertex V E R) (π : List (WalkVertex V E R)),
      π.head? = some ν → π.getLast? = some (starVertex ν) →
      π.IsChain (fun u v ↦ H.Arc u v ∨ H.Arc v u) → H.UnbalancedIn (visited π)) := by
  sorry

/-- Lemma I.3 (Menger's theorem in the walk digraph). Either t paths are
disjoint on object nodes or fewer than t object nodes meet all such paths. -/
theorem mengerInWalkDigraph [Fintype V] [Fintype E] [Fintype R] [AddCommGroup G] [Fintype G]
    (H : PortGraph V E R G) (X X' : Set (Node E R)) (t : ℕ) :
    H.DisjointPaths X X' t ∨
      ∃ Z : Set (Node E R), Z.ncard < t ∧ ∀ π, H.Path X X' π → (Z ∩ nodes π).Nonempty := by
  sorry

/-- Lemma I.4 (Characters). There are |G| complex characters and their sum
vanishes at every nonzero group element. -/
theorem characters (G : Type) [AddCommGroup G] [Fintype G] :
    Fintype.card (AddChar G ℂ) = Fintype.card G ∧
      ∀ ϱ : G, ϱ ≠ 0 → ∑ χ : AddChar G ℂ, χ ϱ = 0 := by
  sorry

/-- Lemma I.5 (Pfaffians). Congruence multiplies the Pfaffian by the
determinant. Ordered diagonal blocks give a product, as do an invertible
initial block T and its Schur complement Fᵀ T⁻¹ F when the last block vanishes. -/
theorem pfaffians [Field K] [CharZero K] [Fintype I] [LinearOrder I]
    (M : Matrix I I K) (hM : Mᵀ = -M) (q : ℕ) (hI : Fintype.card I = 2 * q) :
    (∀ «Π» : Matrix I I K, Pf («Π»ᵀ * M * «Π») = «Π».det * Pf M) ∧
    ∀ I₁ I₂ : Finset I, I₁ ∪ I₂ = Finset.univ → (∀ i ∈ I₁, ∀ j ∈ I₂, i < j) →
      let T := block M I₁ I₁
      let F := block M I₁ I₂
      (F = 0 → Pf M = Pf T * Pf (block M I₂ I₂)) ∧
      (T.det ≠ 0 → block M I₂ I₂ = 0 → Pf M = Pf T * Pf (Fᵀ * T⁻¹ * F)) := by
  sorry

/-- Lemma I.6 (Rational functions). Vanishing partials leave exactly the
rational functions in the remaining variables, fixed by substitution. Regular
functions expand injectively as series, compatibly with partial derivatives. -/
theorem rationalFunctions [Field K] [CharZero K] [Fintype I] (M : Set I) :
    (∀ f : Functions I K, (∀ i ∈ M, ¬ Involves f i) →
      f ∈ IntermediateField.adjoin K (z K '' Mᶜ) ∧ RegularAt M f ∧ ζ M f = f) ∧
    (∀ f : Functions I K, (∀ i, ¬ Involves f i) → ∃ a : K, algebraMap K _ a = f) ∧
    (∃ L : Subfield (Functions I K), ∀ f, f ∈ L ↔ ∀ i ∈ M, ¬ Involves f i) ∧
    (∃ 𝔒 : Subring (Functions I K), (∀ f, f ∈ 𝔒 ↔ RegularAt M f) ∧
      ∃ expand : 𝔒 →+* Series M K, Function.Injective expand ∧
        (∀ f, expand f = expansion M f.val) ∧
        ∀ (f : 𝔒) (i : M), diff i.val f.val ∈ 𝔒 ∧
          expansion M (diff i.val f.val) = MvPowerSeries.pderiv i (expand f) ∧
          (¬ Occurs (expand f) i → ¬ Involves f.val i.val)) := by
  sorry

/-- Lemma I.7 (Matchings). Missing baselines map perfect matchings onto the prescribed binary
selections, preserving labels. The matching signs in the Pfaffian expansion are independent of χ.
Tχ is invertible. For even |F'|, Pf(Tχ) Pf(Ψχ[F']) equals the Pfaffian of Tχ after deleting F',
up to a sign independent of χ. A perfect matching after deleting two leaves gives a port walk. -/
theorem matchings [Fintype V] [Fintype E] [Fintype R] [AddCommGroup G] [Fintype G]
    (H : PortGraph V E R G) [LinearOrder (Node E R)] (F' : Set R) :
    (H.selected '' {M | H.Perfect F' M} = {D | H.Selection D ∧ ports D = F'}) ∧
    (∀ M, H.Perfect F' M → ∑ o ∈ H.selected M, H.γ o = ∑ a ∈ M, H.linkLabel a) ∧
    (∃ s : Finset H.Link → ℤˣ, ∀ χ : AddChar G ℂ,
      Pf (H.withoutLeaves χ F') =
        ∑ M ∈ Finset.univ.filter (H.Perfect F'),
          ((s M : ℤ) : H.𝔽) * algebraMap ℂ H.𝔽 (χ (∑ a ∈ M, H.linkLabel a)) *
            ∏ a ∈ M, z ℂ a) ∧
    (∀ χ, Pf (H.T χ) ≠ 0 ∧ (H.T χ).det ≠ 0) ∧
    (∀ (t : ℕ) (f : Fin t ↪ R), Even t → F' = Set.range f →  -- f orders the distinct leaves of F'.
      ∃ s : ℤˣ, ∀ χ, Pf (H.T χ) * Pf ((H.Ψ χ).submatrix f f) =
        ((s : ℤ) : H.𝔽) * Pf (H.withoutLeaves χ F')) ∧  -- Casting s gives ±1 in H.𝔽 for all χ.
    (∀ f f', F' = {f, f'} → (∃ M, H.Perfect F' M) →
      ∃ w, H.PortWalk w ∧ w.head? = some (mate (leaf f)) ∧ w.getLast? = some (leaf f')) := by
  sorry

/-- Lemma I.8 (Character sums of Pfaffians). A missing label gives a zero
character sum for every test with at most 2(|G| − 1) columns on each side,
with the same number on both sides in any order. -/
theorem characterSumsOfPfaffians [Fintype V] [Fintype E] [Fintype R] [AddCommGroup G] [Fintype G]
    (H : PortGraph V E R G) [LinearOrder (Node E R)] (ρ : G) (hρ : H.Missing ρ)
    (j : ℕ) (hj : j ≤ 2 * (Fintype.card G - 1)) («Π» : Matrix R (Fin (2 * j)) H.𝔽)
    (cols : H.BalancedColumns «Π») :
    ∑ χ : AddChar G ℂ, algebraMap ℂ H.𝔽 (χ (-ρ)) * Pf (H.T χ) * Pf («Π»ᵀ * H.Ψ χ * «Π») = 0 := by
  sorry

/-- Equation (I.1). For a missing label ρ and balanced columns as in Lemma I.8, the sum over χ
of the products Pf(Tχ) Pf(Πᵀ Ψχ Π) weighted by χ(−ρ) vanishes. -/
theorem fourierIdentity [Fintype V] [Fintype E] [Fintype R] [AddCommGroup G] [Fintype G]
    (H : PortGraph V E R G) [LinearOrder (Node E R)] (ρ : G) (hρ : H.Missing ρ)
    (j : ℕ) (hj : j ≤ 2 * (Fintype.card G - 1)) («Π» : Matrix R (Fin (2 * j)) H.𝔽)
    (cols : H.BalancedColumns «Π») :
    ∑ χ : AddChar G ℂ, algebraMap ℂ H.𝔽 (χ (-ρ)) * Pf (H.T χ) * Pf («Π»ᵀ * H.Ψ χ * «Π») = 0 := by
  sorry

/-- Lemma I.9 (Deleting objects). The inverse specializes regularly to the
smaller inverse on surviving nodes with zero cross entries. Its leaf block
and the surviving columns of its leaf rows acquire exactly the stated zero padding. -/
theorem deletingObjects [Fintype V] [Fintype E] [Fintype R] [AddCommGroup G] [Fintype G]
    (H : PortGraph V E R G) (O : Set (Object E R)) (χ : AddChar G ℂ) :
    let M := H.incidentTransitions O
    let U := (H.T χ)⁻¹
    let U' := (H.TAfter χ O)⁻¹
    (∀ x y, RegularAt M (U x y)) ∧
    (∀ x y : Remaining O, ζ M (U x.val y.val) = U' x y) ∧
    (∀ x : Remaining O, ∀ y : Node E R, y.1 ∈ O →
      ζ M (U x.val y) = 0 ∧ ζ M (U y x.val) = 0) ∧
    -- Sum.inr f is the port object for f. In Ψ, each deleted port gives a zero leaf row and column.
    (∀ f g, ζ M (H.Ψ χ f g) =
      if hf : Sum.inr f ∉ O then
        if hg : Sum.inr g ∉ O then H.ΨAfter χ O ⟨f, hf⟩ ⟨g, hg⟩ else 0
      else 0) ∧
    -- In each surviving column of U, the entries in deleted leaf rows specialize to zero.
    (∀ f (y : Remaining O), ζ M (U (leaf f) y.val) =
      if hf : Sum.inr f ∉ O then U' (keptLeaf O ⟨f, hf⟩) y else 0) := by
  sorry

/-- Lemma I.10 (Walk expansion). The inverse is regular at zero transitions.
Only turns on walks from f* to y occur in the expansion of entry (f,y),
which vanishes if no such walk exists. -/
theorem walkExpansion [Fintype V] [Fintype E] [Fintype R] [AddCommGroup G] [Fintype G]
    (H : PortGraph V E R G) (χ : AddChar G ℂ) :
    let U := (H.T χ)⁻¹
    (∀ x y, RegularAt H.transitions (U x y)) ∧
    ∀ (f : R) (y : Node E R),
      let runs := fun π ↦ H.Walk π ∧ π.head? = some (.inl (mate (leaf f))) ∧
        π.getLast? = some (.inl y)
      (∀ a : H.transitions, Occurs (expansion H.transitions (U (leaf f) y)) a →
        -- a.val is the link. Its ordered pair a.val.val gives the positive and negative ends.
        ∃ π, runs π ∧ H.TurnsAt π a.val.val.1 a.val.val.2) ∧
      ((¬ ∃ π, runs π) → U (leaf f) y = 0) := by
  sorry

/-- Lemma I.11 (Rank from disjoint paths). At packing number at most q,
t paths disjoint on object nodes from mates of F' to X give rank at least t − q. -/
theorem rankFromDisjointPaths [Fintype V] [Fintype E] [Fintype R] [AddCommGroup G] [Fintype G]
    (H : PortGraph V E R G) (q : ℕ) (hq : H.PackingAtMost q)
    (F' : Set R) (X : Set (Node E R)) (t : ℕ)
    (paths : H.DisjointPaths ((mate ∘ leaf) '' F') X t) :
    t - q ≤ ((H.T 1)⁻¹.submatrix (fun f : F' ↦ leaf f.val) (fun x : X ↦ x.val)).rank := by
  sorry

/-- Lemma I.12 (Forms on subspaces). Restriction costs at most the sum of
the two codimensions in rank, in particular when the restriction vanishes. -/
theorem formsOnSubspaces [Field K] [Fintype I] [Fintype J] (M : Matrix I J K)
    (Y₁ : Submodule K (I → K)) (Y₂ : Submodule K (J → K)) (t₁ t₂ : ℕ)
    (h₁ : finrank K ((I → K) ⧸ Y₁) ≤ t₁) (h₂ : finrank K ((J → K) ⧸ Y₂) ≤ t₂) :
    M.rank ≤ t₁ + t₂ + restrictedRank M Y₁ Y₂ ∧
      ((∀ a ∈ Y₁, ∀ b ∈ Y₂, a ⬝ᵥ M *ᵥ b = 0) → M.rank ≤ t₁ + t₂) := by
  sorry

/-- Lemma I.13 (A failed test). A missing label gives a nontrivial character
indistinguishable from 1 by pairs and quadruples on subspaces of codimension below c. -/
theorem failedTest [Fintype V] [Fintype E] [Fintype R] [AddCommGroup G] [Fintype G]
    (H : PortGraph V E R G) (ρ : G) (hρ : H.Missing ρ) :
    ∃ (ψ : AddChar G ℂ) (YA : Submodule H.𝔽 (H.A → H.𝔽)) (YB : Submodule H.𝔽 (H.B → H.𝔽)),
      ψ ≠ 1 ∧ finrank H.𝔽 ((H.A → H.𝔽) ⧸ YA) < c G ∧
      finrank H.𝔽 ((H.B → H.𝔽) ⧸ YB) < c G ∧ H.FailedTests ψ YA YB := by
  sorry

/-- Proposition I.14 (A difference of bounded rank). Remove at most 10c + 10 + q vertices X₁
and then only objects to obtain H° = H − O. For every X₂, each balanced collection of port walks
in H − (X₁ ∪ X₂) remains balanced in H° − X₂. A reciprocal rescaling for some nontrivial
character leaves a difference of rank at most 4c on H°. -/
theorem differenceOfBoundedRank [Fintype V] [Fintype E] [Fintype R] [AddCommGroup G] [Fintype G]
    (H : PortGraph V E R G) (q : ℕ) (hq : H.PackingAtMost q) (hG : 2 ≤ Fintype.card G)
    (ρ : G) (hρ : H.Missing ρ) :
    ∃ (X₁ : Set V) (O : Set (Object E R)) (ψ : AddChar G ℂ) (ω : ℂˣ),
      X₁.ncard ≤ 10 * c G + 10 + q ∧ H.atVertices X₁ ⊆ O ∧ ψ ≠ 1 ∧
      (∀ X₂ C, H.Balanced (H.atVertices (X₁ ∪ X₂)) C → H.Balanced (O ∪ H.atVertices X₂) C) ∧
      (H.YAfter ψ ω O).rank ≤ 4 * c G := by
  sorry

/-- Equation (I.2). Under the standing hypotheses of Case 2 in the proof of
Proposition I.14, take the character and subspaces of Lemma I.13. The two
diagonal form values have the same product for 1 and ψ. -/
theorem diagonalProduct [Fintype V] [Fintype E] [Fintype R] [AddCommGroup G] [Fintype G]
    (H : PortGraph V E R G) (q : ℕ) (_hq : H.PackingAtMost q) (_hG : 2 ≤ Fintype.card G)
    (ρ : G) (_hρ : H.Missing ρ)
    (_rankA : 10 * c G + 10 < (H.diagonalBlock H.A).rank)
    (_rankB : 10 * c G + 10 < (H.diagonalBlock H.B).rank)
    (ψ : AddChar G ℂ) (_hψ : ψ ≠ 1)
    (YA : Submodule H.𝔽 (H.A → H.𝔽)) (YB : Submodule H.𝔽 (H.B → H.𝔽))
    (_hA : finrank H.𝔽 ((H.A → H.𝔽) ⧸ YA) < c G)
    (_hB : finrank H.𝔽 ((H.B → H.𝔽) ⧸ YB) < c G) (tests : H.FailedTests ψ YA YB) :
    let A := H.extend H.A
    let B := H.extend H.B
    ∀ a ∈ YA, ∀ a' ∈ YA, ∀ b ∈ YB, ∀ b' ∈ YB,
      H.form 1 (A a) (A a') * H.form 1 (B b) (B b') =
      H.form ψ (A a) (A a') * H.form ψ (B b) (B b') := by
  sorry

/-- Proposition I.15 (Cutting dependent links). Deleting at most cLink ξ q objects ensures that
no port walk traverses an object whose baseline is bad. A separate deletion of at most cLink ξ q
objects and at most 7q vertices ensures that no port walk turns at a bad transition. -/
theorem cuttingDependentLinks [Fintype V] [Fintype E] [Fintype R] [AddCommGroup G] [Fintype G]
    (H : PortGraph V E R G) (q : ℕ) (hq : H.PackingAtMost q)
    (ξ : ℕ) (Ξ : Submodule H.𝔽 (R → H.𝔽)) (hΞ : finrank H.𝔽 Ξ ≤ ξ) :
    (∃ O : Set (Object E R), O.ncard ≤ cLink ξ q ∧ ∀ w, H.Survives O w →
      ∀ o, Traverses w o → ¬ H.Bad Ξ (o, false) (o, true)) ∧  -- Edge left → right, port end → leaf.
    (∃ (O : Set (Object E R)) (X : Set V), O.ncard ≤ cLink ξ q ∧ X.ncard ≤ 7 * q ∧
      ∀ w, H.Survives (O ∪ H.atVertices X) w →
        ∀ x y, H.Transition x y → Turns w x y → ¬ H.Bad Ξ x y) := by
  sorry

/-- Lemma I.16 (Blocking small minimal cuts). A bounded set of unit arcs
contains each arc of each small inclusion-minimal cut or blocks access to
its tail. The set is empty if the minimum capacity exceeds b. -/
theorem blockingSmallMinimalCuts [Fintype I] [Fintype J] (D : Network I J)
    (T₀ : Set I) (hT : D.r ∉ T₀) (b : ℕ) :
    ∃ O : Set J, O.ncard ≤ D.blockingBound T₀ b ∧ (∀ e ∈ O, D.capacity e = 1) ∧
      ∀ «Σ» : Set J, Minimal (D.IsCut T₀) «Σ» → «Σ».ncard ≤ b →
        ∀ e ∈ «Σ», e ∈ O ∨ ¬ D.Reaches O (D.tail e) := by
  sorry

/-!
For I.17–I.22, H denotes the graph currently under consideration. Every
object deletion from H° inherits the packing bound, the missing label and
the rank bound of Proposition I.14. Conversely, a graph with these data
can serve as its own H° with no deletions. In I.21 and I.22 the additional
rank stability of H♮ is explicit.
-/

/-- Lemma I.17 (A rank-stable graph). For H° and its rescaling from
Proposition I.14, delete at most 4c b₀ objects. In the remaining graph
H♮ no deletion of at most b₀ more objects changes the rank of Y. -/
theorem rankStableGraph [Fintype V] [Fintype E] [Fintype R] [AddCommGroup G] [Fintype G]
    (H : PortGraph V E R G) (q : ℕ) (hq : H.PackingAtMost q) (hG : 2 ≤ Fintype.card G)
    (ρ : G) (hρ : H.Missing ρ) (ψ : AddChar G ℂ) (hψ : ψ ≠ 1)
    (ω : ℂˣ) (hY : (H.Y ψ ω).rank ≤ 4 * c G) :
    ∃ O₁ : Set (Object E R), O₁.ncard ≤ 4 * c G * b₀ G q ∧
      ∀ O : Set (Object E R), Disjoint O O₁ → O.ncard ≤ b₀ G q →
        (H.YAfter ψ ω (O₁ ∪ O)).rank = (H.YAfter ψ ω O₁).rank := by
  sorry

/-- Lemma I.18 (Wedges modulo the image). The wedge restricted to ker Y
descends bilinearly to the quotient by im Y. It vanishes exactly for dependent
pairs, and equal nonzero wedges give bases related by a determinant-one matrix.
Independence modulo the image is unchanged by field extension. As in Section I.7,
this applies after any object deletions from H°. -/
theorem wedgesModuloImage [Fintype V] [Fintype E] [Fintype R] [AddCommGroup G] [Fintype G]
    (H : PortGraph V E R G) (q : ℕ) (hq : H.PackingAtMost q) (hG : 2 ≤ Fintype.card G)
    (ρ : G) (hρ : H.Missing ρ) (ψ : AddChar G ℂ) (hψ : ψ ≠ 1)
    (ω : ℂˣ) (hY : (H.Y ψ ω).rank ≤ 4 * c G)
    (K : Type) [Field K] [Algebra H.𝔽 K] :
    let Y := overField K (H.Y ψ ω)
    let W := LinearMap.range Y.mulVecLin
    let U := LinearMap.ker Y.mulVecLin
    (∃ B : ((R → K) ⧸ W) →ₗ[K] ((R → K) ⧸ W) →ₗ[K] (U → U → K),  -- (a) Bilinear in the classes.
      ∀ a b (u v : U), B (bar Y a) (bar Y b) u v = u.val ⬝ᵥ wedge a b *ᵥ v.val) ∧
    (∀ a₁ a₂, Congruent Y (wedge a₁ a₂) 0 ↔ Dependent W a₁ a₂) ∧
    (∀ a₁ a₂ a₃ a₄, Congruent Y (wedge a₁ a₂) (wedge a₃ a₄) →
      LinearIndependent K ![bar Y a₁, bar Y a₂] →
      -- (c) (ā₃, ā₄) = (ā₁, ā₂) B. Column i combines the old pair with coefficients B j i.
      ∃ B : Matrix (Fin 2) (Fin 2) K, B.det = 1 ∧ ∀ i : Fin 2,
        ![bar Y a₃, bar Y a₄] i = ∑ j, B j i • ![bar Y a₁, bar Y a₂] j) ∧
    (∀ (J : Type) (a : J → R → H.𝔽),
      LinearIndependent H.𝔽 (fun j ↦ bar (H.Y ψ ω) (a j)) ↔
        LinearIndependent K (fun j ↦ bar Y (algebraMap H.𝔽 K ∘ a j))) := by
  sorry

/-- Lemma I.19 (Variation identity). For the matrices of any graph obtained
by object deletion from H°, the two derivative wedges agree on ker Y.
In particular every link gives the identity twisted by its character value. -/
theorem variationIdentity [Fintype V] [Fintype E] [Fintype R] [AddCommGroup G] [Fintype G]
    (H : PortGraph V E R G) (q : ℕ) (hq : H.PackingAtMost q) (hG : 2 ≤ Fintype.card G)
    (ρ : G) (hρ : H.Missing ρ) (ψ : AddChar G ℂ) (hψ : ψ ≠ 1)
    (ω : ℂˣ) (hY : (H.Y ψ ω).rank ≤ 4 * c G) :
    (∀ (K : Type) [Field K] [Algebra ℂ K] [Algebra H.𝔽 K] [IsScalarTower ℂ H.𝔽 K]
        (d : H.Variation ψ K),
      let P := overField K H.P
      let Q := overField K (H.Q ψ ω)
      Congruent (overField K (H.Y ψ ω))
        (wedge (P *ᵥ d.a₁) (P *ᵥ d.a₂)) (wedge (Q *ᵥ d.a₁') (Q *ᵥ d.a₂'))) ∧
    (∀ a : H.Link,
      let x := a.val.1
      let y := a.val.2
      let Q := H.Q ψ ω
      Congruent (H.Y ψ ω) (wedge (H.P.col x) (H.P.col y))
        (algebraMap ℂ H.𝔽 (ψ (H.linkLabel a)) • wedge (Q.col x) (Q.col y))) := by
  sorry

/-- Equation (I.3). With the standing graph and the two derivative
factorizations of Lemma I.19, the projected wedges agree modulo im Y. -/
theorem variationWedges [Fintype V] [Fintype E] [Fintype R] [AddCommGroup G] [Fintype G]
    (H : PortGraph V E R G) (q : ℕ) (hq : H.PackingAtMost q) (hG : 2 ≤ Fintype.card G)
    (ρ : G) (hρ : H.Missing ρ) (ψ : AddChar G ℂ) (hψ : ψ ≠ 1)
    (ω : ℂˣ) (hY : (H.Y ψ ω).rank ≤ 4 * c G)
    (K : Type) [Field K] [Algebra ℂ K] [Algebra H.𝔽 K] [IsScalarTower ℂ H.𝔽 K]
    (d : H.Variation ψ K) :
    let P := overField K H.P
    let Q := overField K (H.Q ψ ω)
    Congruent (overField K (H.Y ψ ω))
      (wedge (P *ᵥ d.a₁) (P *ᵥ d.a₂)) (wedge (Q *ᵥ d.a₁') (Q *ᵥ d.a₂')) := by
  sorry

/-- Lemma I.20 (The matrix of an object). After any object deletions from H°, each independent o has
a unique Θₒ with Qₒ = Pₒ Θₒ modulo im Y, and det Θₒ = 1. For ∂ as in I.19, the columns of P̄ₒ ∂Θₒ
lie in the intersection of the object plane 𝒫ₒ and the span of the projections of Pa₁, Pa₂, Qa′₁
and Qa′₂. For this ∂, at most four objects in any jointly independent family have ∂Θₒ ≠ 0. -/
theorem matrixOfObject [Fintype V] [Fintype E] [Fintype R] [AddCommGroup G] [Fintype G]
    (H : PortGraph V E R G) (q : ℕ) (hq : H.PackingAtMost q) (hG : 2 ≤ Fintype.card G)
    (ρ : G) (hρ : H.Missing ρ) (ψ : AddChar G ℂ) (hψ : ψ ≠ 1)
    (ω : ℂˣ) (hY : (H.Y ψ ω).rank ≤ 4 * c G) :
    (∀ o, H.Independent ψ ω o →
      let Θ := H.Θ ψ ω o
      H.IsTheta ψ ω o Θ ∧ (∀ M, H.IsTheta ψ ω o M → M = Θ) ∧ Θ.det = 1 ∧
        ∃ Υ : Matrix R (Fin 2) H.𝔽,
          atObject (H.Q ψ ω) o = atObject H.P o * Θ + H.Y ψ ω * Υ) ∧
    ∀ (K : Type) [Field K] [Algebra ℂ K] [Algebra H.𝔽 K] [IsScalarTower ℂ H.𝔽 K]
        (d : H.Variation ψ K),
      let P := overField K H.P
      let Q := overField K (H.Q ψ ω)
      let project := bar (overField K (H.Y ψ ω))
      let dΘ := fun o ↦ (overField K (H.Θ ψ ω o)).map d.D
      (∀ o, H.Independent ψ ω o → ∀ i,
        project ((atObject P o * dΘ o).col i) ∈ H.plane ψ ω K o ⊓
          Submodule.span K {project (P *ᵥ d.a₁), project (P *ᵥ d.a₂),
                            project (Q *ᵥ d.a₁'), project (Q *ᵥ d.a₂')}) ∧
      (∀ 𝓘, H.Joint ψ ω 𝓘 → {o ∈ 𝓘 | dΘ o ≠ 0}.ncard ≤ 4) := by
  sorry

/-- Lemma I.21 (Where the matrix of an object varies). In H♮ of Lemma I.17,
at most four sets Xₒ of a jointly independent family contain a given vertex.
At such a vertex every transition is dependent modulo Ξₒ. For a mixed
object the graph on Xₒ contains an unbalanced cycle. -/
theorem whereMatrixVaries [Fintype V] [Fintype E] [Fintype R] [AddCommGroup G] [Fintype G]
    (H : PortGraph V E R G) (q : ℕ) (hq : H.PackingAtMost q) (hG : 2 ≤ Fintype.card G)
    (ρ : G) (hρ : H.Missing ρ) (ψ : AddChar G ℂ) (hψ : ψ ≠ 1)
    (ω : ℂˣ) (hY : (H.Y ψ ω).rank ≤ 4 * c G)
    (stable : ∀ O : Set (Object E R), O.ncard ≤ b₀ G q →
      (H.YAfter ψ ω O).rank = (H.Y ψ ω).rank) :
    (∀ 𝓘, H.Joint ψ ω 𝓘 → ∀ v, {o ∈ 𝓘 | v ∈ H.X ψ ω o}.ncard ≤ 4) ∧
    (∀ o, H.Independent ψ ω o → ∀ v ∈ H.X ψ ω o, ∀ x y, H.Transition x y →
      H.vertex x = v → H.Bad (H.Ξ ψ ω o) x y) ∧
    (∀ o, H.Mixed ψ ω o → H.UnbalancedIn (H.X ψ ω o)) := by
  sorry

/-- Lemma I.22 (Few mixed objects). In the rank-stable graph H♮ of Lemma I.17,
a family of mixed objects with all projected columns independent has size
at most q(21b₀ + 1). -/
theorem fewMixedObjects [Fintype V] [Fintype E] [Fintype R] [AddCommGroup G] [Fintype G]
    (H : PortGraph V E R G) (q : ℕ) (hq : H.PackingAtMost q) (hG : 2 ≤ Fintype.card G)
    (ρ : G) (hρ : H.Missing ρ) (ψ : AddChar G ℂ) (hψ : ψ ≠ 1)
    (ω : ℂˣ) (hY : (H.Y ψ ω).rank ≤ 4 * c G)
    (stable : ∀ O : Set (Object E R), O.ncard ≤ b₀ G q →
      (H.YAfter ψ ω O).rank = (H.Y ψ ω).rank)
    (𝓘 : Set (Object E R)) (mixed : ∀ o ∈ 𝓘, H.Mixed ψ ω o) (joint : H.Joint ψ ω 𝓘) :
    𝓘.ncard ≤ q * (21 * b₀ G q + 1) := by
  sorry

end GroupOptimization.DeltaModularIP.Cut
