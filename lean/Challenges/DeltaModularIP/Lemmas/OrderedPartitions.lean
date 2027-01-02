module

public import Challenges.DeltaModularIP.SignedGraphs
public import Challenges.DeltaModularIP.Algorithms
public import Challenges.GroupConstrainedIP.GainGraphs
public import Challenges.DeltaModularIP.Shared.Flows

/-!
# Appendix N. Ordered partitions

Vertices and arcs are numbered in input order. The lists in the tree of cuts keep arc
occurrences separate, even when different walks use the same arc. The tree is described
one branch at a time. A terminal intersection child is distinct from a leaf.
-/

@[expose] public section

noncomputable section

namespace GroupOptimization.DeltaModularIP.OrderedPartitions

open GainGraphs GroupSFM.Machine
open scoped Classical

variable {n m k : ℕ} {G : Type}

/-- Section N.1. The depth bound for the tree of cuts. -/
def cH (cC : ℕ+) : ℕ := 49 * (cC : ℕ) * cR cC

/-- Section N.1. The bound on disregarded occurrences at a leaf. -/
def cD (cC : ℕ+) : ℕ := 16 * (cC : ℕ) + 67 * (cC : ℕ) * cH cC

/-- Section N.1. The bound on the number of fragments. -/
def cK (cC : ℕ+) : ℕ := (cC : ℕ) + cD cC

/-- Section N.1. The initial budget of each portion. -/
def a (cC : ℕ+) : ℚ := 1 / (500 * (cK cC : ℚ))

/-- Section N.1. The mesh for rounding distances, used for n ≥ 1. -/
def η (cC : ℕ+) (n : ℕ) : ℚ := a cC / (2 * n)

/-- Section N.1. The number of basic balls allowed in a Boolean combination. -/
def cN (cC : ℕ+) : ℕ := 2 * cH cC + 32 * cK cC ^ 2

/-- Section N.1. Membership in ηℤ. -/
def Multiple (cC : ℕ+) (n : ℕ) (r : ℚ) : Prop := ∃ j : ℤ, r = j * η cC n

/-- Section N.1. The radius list contains 1/8, every finite distance and the mesh in [0,1]. -/
def Rad (Γ : Network G n m) (cC : ℕ+) : Set ℚ :=
  {r | r = 1/8 ∨ (∃ v w, d Γ v w = ↑r) ∨ (Multiple cC n r ∧ r ∈ Set.Icc 0 1)}

/-- Section N.1. A basic ball is a forward or backward ball of a listed radius. -/
def BasicBall (Γ : Network G n m) (cC : ℕ+) (B : Finset (Fin n)) : Prop :=
  ∃ c, ∃ r ∈ Rad Γ cC, B = backward Γ c r ∨ B = forward Γ c r

/-- Section N.1. A Boolean function of the membership bits in the given balls. -/
def Combination (balls : List (Finset (Fin n))) (S : Finset (Fin n)) : Prop :=
  ∃ χ : List Bool → Bool, ∀ x, x ∈ S ↔ χ (balls.map fun B ↦ decide (x ∈ B)) = true

/-- Section N.1. A cN-set uses at most cN basic balls. Constant functions also give the
unique main stage of the empty graph. -/
def CNSet (Γ : Network G n m) (cC : ℕ+) (S : Finset (Fin n)) : Prop :=
  ∃ balls : List (Finset (Fin n)), balls.length ≤ cN cC ∧
    (∀ B ∈ balls, BasicBall Γ cC B) ∧ Combination balls S

/-- Section N.2. A private chain is indexed by two main stages, the set Y and the vertex c. -/
structure Chain (n : ℕ) where
  S : Finset (Fin n)
  S' : Finset (Fin n)
  Y : Finset (Fin n)
  c : Fin n

/-- Section N.2. The first piece, omitted when empty. -/
def Chain.Q (C : Chain n) := (C.S \ C.S') ∩ C.Y

/-- Section N.2. These and only these indices have a private chain. -/
def Chain.Admissible (C : Chain n) (Γ : Network G n m) (cC : ℕ+) : Prop :=
  CNSet Γ cC C.S ∧ CNSet Γ cC C.S' ∧ C.S' ⊂ C.S ∧ CNSet Γ cC C.Y ∧
    (C.Q = ∅ ∨ Center Γ C.Q C.c)

/-- Section N.2. Emit the piece Q with center c when nonempty, then the remaining vertices
singly with themselves as centers in input order. -/
def emissions (Q : Finset (Fin n)) (c : Fin n) (single : Finset (Fin n)) :
    List (Finset (Fin n) × Fin n) :=
  (if Q = ∅ then [] else [(Q, c)]) ++ (single.sort (· ≤ ·)).map fun v ↦ ({v}, v)

/-- Section N.2. The emissions of a private chain. -/
def Chain.pieces (C : Chain n) := emissions C.Q C.c (C.S \ (C.S' ∪ C.Q))

/-- Section N.2. Starting with S, remove the successive emitted pieces to get the sets
carried by the stages, including both ends of the chain. -/
def Chain.stages (C : Chain n) :=
  C.pieces.scanl (fun X p ↦ X \ p.1) C.S

/-- Lemma N.1. The chain reaches S', every transition emits a centered piece and the
carried sets decrease strictly. Thus no directed cycle can traverse these chains. -/
def Chain.Valid (C : Chain n) (Γ : Network G n m) : Prop :=
  C.stages.getLast? = some C.S' ∧ (∀ p ∈ C.pieces, Center Γ p.1 p.2) ∧
    C.stages.Pairwise (fun X X' ↦ X' ⊂ X)

/-- Lemma N.1. A chain record gives its two main stages, Y, c, the list of carried
sets and each piece with its center. Internal stages are private by chain and position.
Only the two endpoints are identified with main stages by their masks. -/
def Chain.output (C : Chain n) : Value :=
  .pair (.pair (.mask C.S) (.mask C.S')) (.pair (.pair (.mask C.Y) (.idx C.c.val))
    (.pair (.ofList .mask C.stages) (.ofList (fun p ↦ .pair (.mask p.1) (.idx p.2.val)) C.pieces)))

/-- Lemma N.1. The graph lists the distinct main stages and exactly one private chain
per admissible index. The full and empty masks designate the start and finish. -/
def DirectedAcyclicGraph (Γ : Network Unit n m) (cC : ℕ+) (out : Value) : Prop :=
  ∃ (main : List (Finset (Fin n))) (chains : List (Chain n)),
    main.Nodup ∧ (∀ S, S ∈ main ↔ CNSet Γ cC S) ∧ Finset.univ ∈ main ∧ ∅ ∈ main ∧
    chains.Nodup ∧ (∀ C, C ∈ chains ↔ C.Admissible Γ cC) ∧
    (∀ C ∈ chains, C.Valid Γ) ∧ out = .pair (.ofList .mask main) (.ofList Chain.output chains)

/-- Lemma N.1. Vertex count, length numerators and positive denominators, and endpoints in arc
order. For `n = m = 0`, the input contains only index zero and empty vectors. -/
def Network.input (Γ : Network Unit n m) (lengths : IP.Fractions m) : Value :=
  .pair (.idx n) (.pair (.fractions lengths)
    (.vec m fun e ↦ .endpoints (Γ.D.tail e, Γ.D.head e)))

/-- Lemma N.3. A radius in the required interval from the list Rad. -/
def CutRadius (Γ : Network Unit n m) (cC : ℕ+) (r : ℚ) : Prop :=
  r ∈ Rad Γ cC ∧ r ∈ Set.Icc (1/8) (3/16)

variable {Γ : Network Unit n m} {cC : ℕ+}

/-- Section N.5. A path is left intact. Opening a cycle at any chosen closing occurrence
produces a simple path followed, in cyclic order, by that occurrence. -/
structure Opened (Γ : Network Unit n m) where
  path : ArcPath Γ.D
  closing : Option (Fin m)

/-- Section N.5. Match an opened walk to the original walk, allowing rotation only for cycles. -/
def Opened.Opens (W : Walk Γ.D) (O : Opened Γ) : Prop :=
  match O.closing with
  | none => W = O.path.toWalk
  | some e => W.finish = W.start ∧ List.IsRotated W.arcs (O.path.arcs ++ [e])

/-- Sections N.5 and N.6. Delete occurrences longer than b. Divide each surviving run from
the left into maximal consecutive nonempty subpaths of length at most b. Use b = 1/16
for segments and b = a/2 for portions. The next arc, if present, cannot be appended. -/
inductive Divides (Γ : Network Unit n m) (b : ℚ) :
    List (Fin m) → List (List (Fin m)) → Prop
  | nil : Divides Γ b [] []
  | delete {e w L} (long : b < Γ.ℓ e) (rest : Divides Γ b w L) :
      Divides Γ b (e :: w) L
  | keep {p w L} (nonempty : p ≠ []) (short : (p.map Γ.ℓ).sum ≤ b)
      (maximal : ∀ e ∈ w.head?, b < (p.map Γ.ℓ).sum + Γ.ℓ e) (rest : Divides Γ b w L) :
      Divides Γ b (p ++ w) (p :: L)

/-- Section N.5. The segments of the opened list, numbered in any order. -/
def Segments (O : List (Opened Γ)) (ζ : List (List (Fin m))) : Prop :=
  ∃ L, List.Forall₂ (fun W parts ↦ Divides Γ (1/16) W.path.arcs parts) O L ∧
    ζ.Perm L.flatten

/-- Section N.5. Both ends of the arc are in the indicated child or cell. -/
def Inside (Γ : Network Unit n m) (S : Finset (Fin n)) (e : Fin m) : Prop :=
  Γ.D.tail e ∈ S ∧ Γ.D.head e ∈ S

/-- Section N.5, halving a part. The median arc splits π into π⁻, the arc itself and π⁺.
Each of the two subpaths has at most half the length of π. -/
def Median (Γ : Network Unit n m) (π πMinus : List (Fin m)) (e : Fin m) (πPlus : List (Fin m)) :
    Prop :=
  π = πMinus ++ e :: πPlus ∧ (πMinus.map Γ.ℓ).sum ≤ (π.map Γ.ℓ).sum / 2 ∧
    (πPlus.map Γ.ℓ).sum ≤ (π.map Γ.ℓ).sum / 2

/-- Section N.5. The three nonterminal children with their inherited part of the current
segment. The intersection child is terminal and cannot lead to a leaf. -/
def NextChild (S BMinus BPlus S' : Finset (Fin n)) (πMinus πPlus π' : List (Fin m)) : Prop :=
  S'.Nonempty ∧
    ((S' = (S ∩ BMinus) \ BPlus ∧ π' = πMinus) ∨
     (S' = (S ∩ BPlus) \ BMinus ∧ π' = πPlus) ∨
     (S' = S \ (BMinus ∪ BPlus) ∧ π' = []))

/-- Section N.5. A branch from the current cell S to leaf T, recording both balls per cut.
The list begins with the part of the current segment, followed by the untouched
segments. The counter t belongs to the current segment. -/
inductive Branch (Γ : Network Unit n m) (cC : ℕ+) (walks : List (Walk Γ.D))
    (T : Finset (Fin n)) :
    Finset (Fin n) → List (List (Fin m)) → ℕ → List (Finset (Fin n)) → Prop
  | leaf (t) : Branch Γ cC walks T T [] t []
  | skip {S π ζ t balls} (done : π = [] ∨ t = cR cC)
      (rest : Branch Γ cC walks T S ζ 0 balls) :
      Branch Γ cC walks T S (π :: ζ) t balls
  | cut {S S' π π' πMinus πPlus e ζ t balls rMinus rPlus BMinus BPlus}
      (room : t < cR cC) (median : Median Γ π πMinus e πPlus)
      (minus : CutRadius Γ cC rMinus) (plus : CutRadius Γ cC rPlus)
      (back : BMinus = backward Γ (Γ.D.tail e) rMinus)
      (front : BPlus = forward Γ (Γ.D.head e) rPlus)
      (fewBack : crossings Γ (walks.flatMap Walk.arcs) BMinus ≤ 33 * (cC : ℕ))
      (fewFront : crossings Γ (walks.flatMap Walk.arcs) BPlus ≤ 33 * (cC : ℕ))
      (child : NextChild S BMinus BPlus S' πMinus πPlus π')
      (rest : Branch Γ cC walks T S' (π' :: ζ) (t + 1) balls) :
      Branch Γ cC walks T S (π :: ζ) t (BMinus :: BPlus :: balls)

/-- Section N.5. A leaf cell T of the tree for the hidden list, with the closing choices,
segments and branch balls of its construction. Empty children are omitted. -/
structure Leaf (Γ : Network Unit n m) (cC : ℕ+) where
  walks : List (Walk Γ.D)
  short : ShortList Γ cC walks
  opened : List (Opened Γ)
  opening : List.Forall₂ Opened.Opens walks opened
  ζ : List (List (Fin m))
  segments : Segments opened ζ
  T : Finset (Fin n)
  nonempty : T.Nonempty
  balls : List (Finset (Fin n))
  branch : Branch Γ cC walks T Finset.univ ζ 0 balls

/-- Lemma N.4. After opening, disregard long occurrences and those crossing a branch ball. -/
def Leaf.Skip (L : Leaf Γ cC) (e : Fin m) : Prop :=
  1/16 < Γ.ℓ e ∨ ∃ B ∈ L.balls, Crosses Γ B e

/-- Lemma N.4. Count a closing occurrence just once even if it is also long or crossing. -/
def Leaf.disregarded (L : Leaf Γ cC) : List (Fin m) :=
  L.opened.flatMap fun W ↦ W.closing.toList ++ W.path.arcs.filter fun e ↦ decide (L.Skip e)

/-- Lemma N.4. Split each opened walk at every disregarded occurrence. Each component
starts at the first vertex or the head of a deleted arc, even when it has no arcs.
Keep the components wholly in T, allowing any order of the whole paths. -/
def Leaf.DeletionFragments (L : Leaf Γ cC) (F : List (ArcPath Γ.D)) : Prop :=
  let skip e := decide (L.Skip e)
  let parts := L.opened.flatMap fun W ↦
    let starts := W.path.start :: (W.path.arcs.filter skip).map Γ.D.head
    starts.zip (W.path.arcs.splitOnP skip)
  (F.map fun P ↦ (P.start, P.arcs)).Perm
    (parts.filter fun p ↦ decide (∀ v ∈ p.1 :: p.2.map Γ.D.head, v ∈ L.T))

/-- Lemma N.4 and Section N.6. The bounds and arc multiplicities required of a
decomposition into simple paths in T. The paths may share vertices. -/
def Leaf.Fragments (L : Leaf Γ cC) (F : List (ArcPath Γ.D)) : Prop :=
  let kept := L.opened.flatMap fun W ↦
    W.path.arcs.filter fun e ↦ decide (Inside Γ L.T e ∧ ¬ L.Skip e)
  let arcs := F.flatMap fun P ↦ P.arcs
  F.length ≤ cK cC ∧ (∀ P ∈ F, ∀ v ∈ P.toWalk.verts, v ∈ L.T) ∧
    arcs.Perm kept ∧ (arcs.map Γ.ℓ).sum < 1/1000

/-- Section N.6. For any decomposition satisfying `Leaf.Fragments`, delete heavy occurrences, then
take the successive maximal portions. Only nonempty arc lists are numbered. -/
structure Portions (Γ : Network Unit n m) (cC : ℕ+) (k : ℕ) where
  leaf : Leaf Γ cC
  fragments : List (ArcPath Γ.D)
  data : leaf.Fragments fragments
  path : Fin k → ArcPath Γ.D
  division : ∃ L, List.Forall₂ (fun F parts ↦ Divides Γ (a cC / 2) F.arcs parts) fragments L ∧
    (List.ofFn fun i ↦ (path i).arcs).Perm L.flatten

/-- Section N.6. A vertex occurring on some portion. -/
def Portions.Vertex (P : Portions Γ cC k) (x : Fin n) : Prop :=
  ∃ i, x ∈ (P.path i).toWalk.verts

/-- Section N.6. Round up to ηℤ and cap at one. `recTopCoe 1` gives one for unreachable pairs. -/
def ρ (Γ : Network Unit n m) (cC : ℕ+) (u v : Fin n) : ℚ :=
  (d Γ u v).recTopCoe 1 fun r ↦ min 1 (η cC n * ⌈r / η cC n⌉)

/-- Section N.6. The suffix sum ψ starting at the first vertex of a remaining part. -/
def ψ (Γ : Network Unit n m) (cC : ℕ+) (vs : List (Fin n)) : ℚ :=
  (List.zipWith (ρ Γ cC) vs vs.tail).sum

/-- Section N.6. Configuration data, independent of the portions. Indices outside the
active set are finished. Validity of the budgets and sets is checked separately. -/
structure Configuration (n k : ℕ) where
  active : Finset (Fin k)
  h : Fin k → Fin n
  b : Fin k → ℚ
  Ξ : Fin k → Finset (Fin n)

/-- Section N.6. A backward ball of radius in ηℤ ∩ [1/8,3/16]. -/
def MeshBall (Γ : Network Unit n m) (cC : ℕ+) (B : Finset (Fin n)) : Prop :=
  ∃ c r, Multiple cC n r ∧ CutRadius Γ cC r ∧ B = backward Γ c r

/-- Section N.6. Each budget lies in ηℤ ∩ [0,a] and each Ξ is empty or the intersection
of at most k of the allowed backward balls. -/
def Configuration.Valid (ω : Configuration n k) (Γ : Network Unit n m) (cC : ℕ+) : Prop :=
  ∀ i, Multiple cC n (ω.b i) ∧ ω.b i ∈ Set.Icc 0 (a cC) ∧
    (ω.Ξ i = ∅ ∨ ∃ balls : List (Finset (Fin n)), balls.length ≤ k ∧
      (∀ B ∈ balls, MeshBall Γ cC B) ∧ ∀ x, x ∈ ω.Ξ i ↔ ∀ B ∈ balls, x ∈ B)

/-- Section N.6. A(ω) is the part of T in an active forward ball Fᵢ and in none of the
exclusions Xᵢ, including the exclusions of finished portions. -/
def A (P : Portions Γ cC k) (ω : Configuration n k) : Finset (Fin n) :=
  let F i := forward Γ (ω.h i) (ω.b i)
  let X i := ω.Ξ i ∩ backward Γ (ω.h i) (a cC)
  (P.leaf.T ∩ ω.active.biUnion F) \ Finset.univ.biUnion X

/-- Section N.6. Initially all portions are active at their first vertex with budget a. -/
def initial (P : Portions Γ cC k) : Configuration n k where
  active := Finset.univ
  h i := (P.path i).start
  b _ := a cC
  Ξ _ := ∅

/-- Section N.6. E is the set of vertices already emitted from T. The remaining vertices
are kept in portion order. -/
def remaining (P : Portions Γ cC k) (E : Finset (Fin n)) (i : Fin k) :=
  (P.path i).toWalk.verts.filter fun x ↦ decide (x ∉ E)

/-- Section N.6, (M1) and (M2). The unemitted set is A(ω). Emitted vertices form a prefix
of each portion. An active portion's remaining suffix starts at hᵢ and has rounded length
ψ_{Pᵢ}(hᵢ) ≤ bᵢ. A finished portion is fully emitted with its head at the last vertex. -/
def Invariant (P : Portions Γ cC k) (ω : Configuration n k) (E : Finset (Fin n)) : Prop :=
  E ⊆ P.leaf.T ∧ P.leaf.T \ E = A P ω ∧ ∀ i,
    let vs := (P.path i).toWalk.verts
    let rest := remaining P E i
    (vs.filter fun x ↦ decide (x ∈ E)) ++ rest = vs ∧
      if i ∈ ω.active then rest.head? = some (ω.h i) ∧ ψ Γ cC rest ≤ ω.b i
      else rest = [] ∧ ω.h i = (P.path i).finish

/-- Section N.6. A remaining arc belongs to a portion and neither end has been emitted. -/
def RemainingArc (P : Portions Γ cC k) (E : Finset (Fin n)) (e : Fin m) : Prop :=
  (∃ i, e ∈ (P.path i).arcs) ∧ Γ.D.tail e ∉ E ∧ Γ.D.head e ∉ E

/-- Section N.6. At a threshold s the ball about h uses rounded distances towards h. -/
def roundedBall (Γ : Network Unit n m) (cC : ℕ+) (h : Fin n) (s : ℝ) : Finset (Fin n) :=
  Finset.univ.filter fun x ↦ (ρ Γ cC x h : ℝ) ≤ s

/-- Lemma N.5. The threshold avoids entrances by remaining arcs and leaves slack
of 3a for every active head inside the ball. -/
def GoodBall (P : Portions Γ cC k) (ω : Configuration n k) (E : Finset (Fin n))
    (i : Fin k) (s : ℝ) : Prop :=
  let B := roundedBall Γ cC (ω.h i) s
  s ∈ Set.Icc (1/8) (3/16) ∧ (∀ e, RemainingArc P E e → ¬ Enters Γ B e) ∧
    ∀ l ∈ ω.active, ω.h l ∈ B → (ρ Γ cC (ω.h l) (ω.h i) : ℝ) ≤ s - 3 * (a cC : ℝ)

/-- Lemma N.5. Round the threshold down to the mesh to obtain the basic ball radius. -/
def meshRadius (cC : ℕ+) (n : ℕ) (s : ℝ) : ℚ := η cC n * ⌊s / (η cC n : ℝ)⌋

/-- Section N.6. A step chooses a good ball for each active portion and one index j*.
Thresholds for finished portions have no effect. -/
structure Choice (k : ℕ) where
  s : Fin k → ℝ
  j : Fin k

/-- Section N.6. M(l) lists the active balls containing head l. -/
def M (Γ : Network Unit n m) (cC : ℕ+) (ω : Configuration n k) (z : Choice k) (l : Fin k) :=
  ω.active.filter fun i ↦ ω.h l ∈ roundedBall Γ cC (ω.h i) (z.s i)

/-- Section N.6. Choose j* with M(j*) maximal under inclusion among the active indices. -/
def Selected (P : Portions Γ cC k) (ω : Configuration n k) (E : Finset (Fin n))
    (z : Choice k) : Prop :=
  (∀ i ∈ ω.active, GoodBall P ω E i (z.s i)) ∧ z.j ∈ ω.active ∧
    ∀ l ∈ ω.active, M Γ cC ω z z.j ⊆ M Γ cC ω z l → M Γ cC ω z l = M Γ cC ω z z.j

/-- Section N.6. B is the intersection of the balls containing the chosen head u. -/
def B (Γ : Network Unit n m) (cC : ℕ+) (ω : Configuration n k) (z : Choice k) :=
  Finset.univ.filter fun x ↦
    ∀ i ∈ M Γ cC ω z z.j, x ∈ roundedBall Γ cC (ω.h i) (z.s i)

/-- Section N.6. I comprises the active indices with heads in B. -/
def I (Γ : Network Unit n m) (cC : ℕ+) (ω : Configuration n k) (z : Choice k) :=
  ω.active.filter fun l ↦ ω.h l ∈ B Γ cC ω z

/-- Lemma N.6(v). The vertices of a remaining part lying in B, in their original order. -/
def inBall (P : Portions Γ cC k) (ω : Configuration n k) (E : Finset (Fin n))
    (z : Choice k) (l : Fin k) :=
  (remaining P E l).filter fun x ↦ decide (x ∈ B Γ cC ω z)

/-- Section N.6. The consumed vertices are those of the selected initial subpaths. -/
def consumed (P : Portions Γ cC k) (ω : Configuration n k) (E : Finset (Fin n))
    (z : Choice k) :=
  (I Γ cC ω z).biUnion fun l ↦ (inBall P ω E z l).toFinset

/-- Section N.6. The first vertex after the consumed prefix, if any. -/
def nextHead (P : Portions Γ cC k) (ω : Configuration n k) (E : Finset (Fin n))
    (z : Choice k) (l : Fin k) :=
  ((remaining P E l).dropWhile fun x ↦ decide (x ∈ B Γ cC ω z)).head?

/-- Section N.6. Selected portions set Ξ to B. A continuing portion pays the rounded distance to
its new head. A newly finished portion moves its head to the last vertex and gets zero budget.
Unselected portions, including previously finished ones, keep all their data. -/
def update (P : Portions Γ cC k) (ω : Configuration n k) (E : Finset (Fin n))
    (z : Choice k) : Configuration n k :=
  let chosen := I Γ cC ω z
  let next := nextHead P ω E z
  { active := ω.active.filter fun l ↦ l ∉ chosen ∨ (next l).isSome
    h := fun l ↦ if l ∈ chosen then (next l).getD (P.path l).finish else ω.h l
    b := fun l ↦ if l ∈ chosen then
        match next l with
        | some v => ω.b l - ρ Γ cC (ω.h l) v
        | none => 0
      else ω.b l
    Ξ := fun l ↦ if l ∈ chosen then B Γ cC ω z else ω.Ξ l }

/-- Section N.6. Y uses the old and new heads of the selected portions. -/
def Y (Γ : Network Unit n m) (cC : ℕ+) (ω ω' : Configuration n k) (z : Choice k) :=
  let chosen := I Γ cC ω z
  B Γ cC ω z ∩ (chosen.biUnion fun l ↦ forward Γ (ω.h l) (a cC)) ∩
    (chosen.biUnion fun l ↦ backward Γ (ω'.h l) (a cC))

/-- Section N.6. A record of an emission from S to S'. Store the actual piece separately
so that its agreement with (S ∖ S') ∩ Y is a conclusion. -/
structure Move (n : ℕ) extends Chain n where
  piece : Finset (Fin n)

/-- Section N.6. First emit T ∖ A(ω₀) singly. As Y is empty the vertex c is immaterial. -/
def first (P : Portions Γ cC k) : Move n where
  S := P.leaf.T
  S' := A P (initial P)
  Y := ∅
  c := P.leaf.nonempty.choose
  piece := ∅

/-- Section N.6. One step emits Q = A(ω) ∩ Y with center u before the single vertices. -/
def step (P : Portions Γ cC k) (ω : Configuration n k) (E : Finset (Fin n))
    (z : Choice k) : Move n :=
  let ω' := update P ω E z
  let test := Y Γ cC ω ω' z
  { S := A P ω, S' := A P ω', Y := test, c := ω.h z.j, piece := A P ω ∩ test }

/-- Section N.6. The actual emissions in order, including each single vertex separately. -/
def Move.events (R : Move n) :=
  (emissions R.piece R.c (R.S \ (R.S' ∪ R.piece))).map Prod.fst

/-- Section N.6. All vertices emitted in a given list of pieces. -/
def emitted (pieces : List (Finset (Fin n))) : Finset (Fin n) :=
  pieces.foldl (· ∪ ·) ∅

/-- Section N.6. All finite runs, counting the steps after the first emissions. Each step
may use any permitted choice. No preservation or termination property is assumed. -/
inductive Run (P : Portions Γ cC k) :
    List (Move n) → Configuration n k → Finset (Fin n) → Prop
  | start : Run P [] (initial P) (emitted (first P).events)
  | advance {moves ω E z} (before : Run P moves ω E) (choice : Selected P ω E z) :
      Run P (moves ++ [step P ω E z]) (update P ω E z) (E ∪ emitted (step P ω E z).events)

/-- Lemma N.8. Each pair of consecutive sets, augmented by the same later set,
indexes an admissible chain with precisely the piece and singles emitted in the move.
With no moves left the final set is the later set. -/
def ScheduleSegment (Γ : Network Unit n m) (cC : ℕ+) (later : Finset (Fin n)) :
    Finset (Fin n) → List (Move n) → Prop
  | S, [] => S = later ∧ CNSet Γ cC S
  | S, R :: moves =>
      let C : Chain n := ⟨R.S ∪ later, R.S' ∪ later, R.Y, R.c⟩
      S = C.S ∧ C.Admissible Γ cC ∧ R.piece = C.Q ∧ R.events = C.pieces.map Prod.fst ∧
        ScheduleSegment Γ cC later C.S' moves

/-- Lemma N.8. Omit the repeated initial set when there are no first emissions.
The last configuration already supplies the final later set. -/
def schedule (P : Portions Γ cC k) (moves : List (Move n)) :=
  if P.leaf.T = A P (initial P) then moves else first P :: moves

/-- Lemma N.8. Check every prefix of actual emissions, including those ending just
after a piece or partway through the single vertices of a step. -/
def FewFragmentCrossings (P : Portions Γ cC k) (moves : List (Move n)) : Prop :=
  ∀ pieces, List.IsPrefix pieces ((first P :: moves).flatMap Move.events) →
    crossings Γ (P.fragments.flatMap fun F ↦ F.arcs) (emitted pieces) ≤ 5 * cK cC

/-! ## Statements -/
/-- Lemma N.1 (The directed acyclic graph of c_N-sets). For fixed positive cC, construct all
distinct c_N-set stages and their admissible private chains in strongly polynomial time from Γ
and its lengths. For the empty graph the sole stage is both start and finish. The index unit
in `start` permits this construction even when every input vector is empty.
With `s = n + m` and initial
width `w`, `StrongRun` bounds charged operations by `(s + 2)^d₁` and width by `(s + w + 2)^d₂`. -/
theorem directedAcyclicGraph (cC : ℕ+) :
    ∃ (q : Program) (d₁ d₂ : ℕ), ∀ (n m : ℕ) (Γ : Network Unit n m),
      ∀ lengths : IP.Fractions m, lengths.val = Γ.ℓ →
        StrongRun q d₁ d₂ (n + m) (Γ.input lengths) (DirectedAcyclicGraph Γ cC) := by
  sorry

/-- Lemma N.2 (Potentials on a piece). If every simple cycle of nonzero label has
length at least one, the labels of fixed shortest walks from the center give a
potential on all arcs of the piece shorter than 1/4. -/
theorem potentialsOnAPiece [AddCommGroup G] [Fintype G] (Γ : Network G n m)
    (cycles : ∀ C : SimpleCycle Γ.D, C.gain ≠ 0 → 1 ≤ (C.arcs.map Γ.ℓ).sum)
    (Q : Finset (Fin n)) (c : Fin n) (center : Center Γ Q c) (φ : Fin n → G)
    (paths : ∀ x ∈ Q, ∃ W : Walk Γ.D, W.start = c ∧ W.finish = x ∧
      ↑(W.arcs.map Γ.ℓ).sum = d Γ c x ∧ W.gain = φ x) :
    ∀ e, Γ.D.tail e ∈ Q → Γ.D.head e ∈ Q → Γ.ℓ e < 1/4 →
      Γ.D.gain e = φ (Γ.D.head e) - φ (Γ.D.tail e) := by
  sorry

/-- Lemma N.3 (Radii with few crossings). For the fixed short list, every vertex
has backward and forward radii in Rad ∩ [1/8,3/16] with at most 33cC crossings each. -/
theorem radiiWithFewCrossings (walks : List (Walk Γ.D)) (short : ShortList Γ cC walks)
    (c : Fin n) :
    ∃ rMinus rPlus, CutRadius Γ cC rMinus ∧ CutRadius Γ cC rPlus ∧
      crossings Γ (walks.flatMap Walk.arcs) (backward Γ c rMinus) ≤ 33 * (cC : ℕ) ∧
      crossings Γ (walks.flatMap Walk.arcs) (forward Γ c rPlus) ≤ 33 * (cC : ℕ) := by
  sorry

/-- Equation (N.1) (Halving a part). Under the median-arc and radius assumptions of
Section N.5, each child in just one ball contains arcs of π only from the corresponding
half. No arc of π has both ends in the child outside both balls. The cut vertices need
not belong to S. -/
theorem halvingAPart (S : Finset (Fin n)) (ζ : ArcPath Γ.D)
    (short : (ζ.arcs.map Γ.ℓ).sum ≤ 1/16) (π πMinus πPlus : List (Fin m))
    (part : List.IsInfix π ζ.arcs) (e : Fin m) (median : Median Γ π πMinus e πPlus)
    (rMinus rPlus : ℚ) (hm : rMinus ∈ Set.Icc (1/8) (3/16))
    (hp : rPlus ∈ Set.Icc (1/8) (3/16)) :
    let BMinus := backward Γ (Γ.D.tail e) rMinus
    let BPlus := forward Γ (Γ.D.head e) rPlus
    (∀ f ∈ π, Inside Γ ((S ∩ BMinus) \ BPlus) f → f ∈ πMinus) ∧
    (∀ f ∈ π, Inside Γ ((S ∩ BPlus) \ BMinus) f → f ∈ πPlus) ∧
    (∀ f ∈ π, ¬ Inside Γ (S \ (BMinus ∪ BPlus)) f) := by
  sorry

/-- Lemma N.4 (Leaves of the tree). Delete the at most cD closing, long or branch-ball
crossing occurrences from the walks. The resulting subpaths wholly in the leaf form
at most cK simple paths of total length less than 1/1000. -/
theorem leavesOfTheTree (L : Leaf Γ cC) :
    L.disregarded.length ≤ cD cC ∧ ∃ F, L.Fragments F ∧ L.DeletionFragments F := by
  sorry

/-- Lemma N.5 (Good balls). At a configuration satisfying (M1) and (M2) with an
active portion, every active head admits a ball with no entrance and with slack.
Rounding its threshold down gives a basic backward ball in the stated range. -/
theorem goodBalls (P : Portions Γ cC k) (ω : Configuration n k) (E : Finset (Fin n))
    (valid : ω.Valid Γ cC) (inv : Invariant P ω E) (active : ω.active.Nonempty) :
    ∀ i ∈ ω.active, ∃ s, GoodBall P ω E i s ∧
      let r := meshRadius cC n s
      roundedBall Γ cC (ω.h i) s = backward Γ (ω.h i) r ∧
        Multiple cC n r ∧ CutRadius Γ cC r := by
  sorry

/-- Lemma N.6 (The selected heads). Under (M1) and (M2), choose good balls and a
maximal M(j*). The selected heads are close in both directions. No remaining arc
enters B, outside vertices have slack, and B takes exactly the initial subpaths
of the selected remaining parts. -/
theorem selectedHeads (P : Portions Γ cC k) (ω : Configuration n k) (E : Finset (Fin n))
    (valid : ω.Valid Γ cC) (inv : Invariant P ω E) (z : Choice k) (choice : Selected P ω E z) :
    let u := ω.h z.j
    let ball := B Γ cC ω z
    let chosen := I Γ cC ω z
    (z.j ∈ M Γ cC ω z z.j ∩ chosen ∧ ball ⊆ roundedBall Γ cC u (z.s z.j)) ∧
    (∀ l ∈ chosen, ρ Γ cC u (ω.h l) ≤ 3/16 ∧ ρ Γ cC (ω.h l) u ≤ 3/16) ∧
    (∀ e, RemainingArc P E e → ¬ Enters Γ ball e) ∧
    (∀ y ∉ ball, ∀ l ∈ chosen, 3 * a cC < ρ Γ cC y (ω.h l)) ∧
    (∀ l ∈ ω.active, List.IsPrefix (inBall P ω E z l) (remaining P E l) ∧
      (l ∉ chosen → inBall P ω E z l = []) ∧ (l ∈ chosen → ω.h l ∈ inBall P ω E z l)) ∧
    (∀ x, (P.Vertex x ∧ x ∉ E ∧ x ∈ ball) ↔ x ∈ consumed P ω E z) := by
  sorry

/-- Lemma N.7 (One step). For the chosen good balls and maximal head under (M1)
and (M2), the update shrinks A and removes Q with center u. Q contains every
consumed vertex, all other unemitted portion vertices remain, and the new
configuration satisfies (M1) and (M2) after the emissions. -/
theorem oneStep (P : Portions Γ cC k) (ω : Configuration n k) (E : Finset (Fin n))
    (valid : ω.Valid Γ cC) (inv : Invariant P ω E) (z : Choice k) (choice : Selected P ω E z) :
    let ω' := update P ω E z
    let R := step P ω E z
    let Q := R.piece
    let u := ω.h z.j
    (A P ω' ⊆ A P ω ∧ Q ⊆ A P ω \ A P ω' ∧ Q = (A P ω \ A P ω') ∩ R.Y) ∧
    (consumed P ω E z ⊆ Q ∧ u ∈ Q ∧ Center Γ Q u) ∧
    (∀ x, P.Vertex x → x ∉ E → x ∉ consumed P ω E z → x ∈ A P ω') ∧
    (ω'.Valid Γ cC ∧ Invariant P ω' (E ∪ emitted R.events)) := by
  sorry

/-- Lemma N.8 (Emptying a leaf). The process emits all of T in at most 4cK n steps.
The bound applies to every run, and a step is possible whenever a portion is active.
Adjoining any disjoint Boolean combination of the branch balls gives a schedule segment.
At every moment at most 5cK fragment occurrences have one end emitted. -/
theorem emptyingALeaf (P : Portions Γ cC k) :
    (∃ moves ω, Run P moves ω P.leaf.T ∧ ω.active = ∅) ∧
    ∀ moves ω E, Run P moves ω E →
      moves.length ≤ 4 * cK cC * n ∧
      (ω.active.Nonempty → ∃ z, Selected P ω E z) ∧
      (ω.active = ∅ → E = P.leaf.T ∧ ∀ later, Disjoint later P.leaf.T →
        Combination P.leaf.balls later →
        ScheduleSegment Γ cC later (P.leaf.T ∪ later) (schedule P moves)) ∧
      FewFragmentCrossings P moves := by
  sorry

end GroupOptimization.DeltaModularIP.OrderedPartitions
