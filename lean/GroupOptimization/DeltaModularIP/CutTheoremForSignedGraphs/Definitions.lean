import Challenges.DeltaModularIP.Shared.PortWalks
import GroupOptimization.DeltaModularIP.Defs
import GroupOptimization.DeltaModularIP.Shared.WalkIndices

/-!
# Appendix I. Proof of the cut theorem for signed graphs

We keep edge and port identities throughout. A leaf is indexed by its port, and
deletions retain the original names of the surviving objects and indeterminates.
-/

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

section

variable (H : PortGraph V E R G)

theorem walkDigraph_aux_mate (x : Node E R) : mate (mate x) = x := by
  simp [mate]

theorem walkDigraph_aux_star (v : WalkVertex V E R) :
    starVertex (starVertex v) = v := by
  cases v <;> simp [starVertex,walkDigraph_aux_mate,SignedGraph.mate]

theorem walkDigraph_aux_arc (v w : WalkVertex V E R) (h : H.Arc v w) :
    H.Arc (starVertex w) (starVertex v) := by
  rcases h with ⟨x,hx,h,⟨rfl,rfl⟩ | ⟨rfl,rfl⟩⟩
  · exact ⟨x,hx,h,Or.inr ⟨by simp [starVertex,SignedGraph.mate],rfl⟩⟩
  · exact ⟨x,hx,h,Or.inl ⟨by simp [starVertex,walkDigraph_aux_mate],rfl⟩⟩

theorem walkDigraph_aux_out (x : Node E R) (v : WalkVertex V E R) :
    H.Arc (.inl x) v ↔ IsEnd x ∧ v = .inr (H.vertex x,-H.sign x) := by
  constructor
  · rintro ⟨y,hy,_,⟨h,rfl⟩ | ⟨h,_⟩⟩
    · cases Sum.inl.inj h
      exact ⟨hy,rfl⟩
    · contradiction
  · rintro ⟨hx,rfl⟩
    exact ⟨x,hx,by simp,Or.inl ⟨rfl,rfl⟩⟩

theorem walkDigraph_aux_in (y : Node E R) (v : WalkVertex V E R) :
    H.Arc v (.inl y) ↔ IsEnd (mate y) ∧ v = .inr (H.vertex (mate y),H.sign (mate y)) := by
  constructor
  · rintro ⟨x,hx,_,⟨_,h⟩ | ⟨rfl,h⟩⟩
    · contradiction
    · rw [Sum.inl.inj h,walkDigraph_aux_mate]
      exact ⟨hx,rfl⟩
  · rintro ⟨hx,rfl⟩
    exact ⟨mate y,hx,by simp,Or.inr ⟨rfl,by rw [walkDigraph_aux_mate]⟩⟩

def walkDigraph_aux_erase : WalkVertex V E R → Option (Node E R)
  | .inl x => some x
  | .inr _ => none

end
end GroupOptimization.DeltaModularIP.Cut
end
