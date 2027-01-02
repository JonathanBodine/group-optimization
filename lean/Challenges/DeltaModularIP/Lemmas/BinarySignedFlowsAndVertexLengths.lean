import Challenges.DeltaModularIP.SignedGraphs
import Challenges.DeltaModularIP.Optimization
import Challenges.GroupConstrainedIP.Lemmas.PackingData
import Challenges.DeltaModularIP.Shared.Flows

/-!
# Appendix M. Binary signed flows and vertex lengths

In §§M.1–M.3 the vertices and edges of H are numbered separately by Fin n and Fin m.
In §M.4 we use Paper II's arc-indexed directed walks, paths and simple cycles. A gain
is an additive label. Distinct positions in a family may carry the same cycle or path.
-/

noncomputable section

namespace GroupOptimization.DeltaModularIP

open Matrix GroupSFM.Machine GainGraphs
open scoped Classical

variable {n m : ℕ}

namespace SignedFlows

variable (H : SignedGraph (Fin n) (Fin m))

export SignedCycles (Loopless)

/-- Section M.1. A change at y is a binary vector in the kernel of P_H^y. -/
def Change (y z : Fin m → ℤ) : Prop := Binary z ∧ changedIncidence H y *ᵥ z = 0

/-- Section M.1. Flip the coordinates in the support of z. -/
def flip (y z : Fin m → ℤ) : Fin m → ℤ := fun e ↦ y e + (1 - 2 * y e) * z e

/-- Section M.1. The cut expression q_{X,e} at z. -/
def q (X : Finset (Fin n)) (e : Fin m) (z : Fin m → ℝ) : ℝ :=
  (∑ f ∈ cut H X, z f) - 2 * z e

/-- Lemma M.1. The real cone cut out by nonnegativity, conservation and the cut bounds. -/
def K (y : Fin m → ℤ) : Set (Fin m → ℝ) :=
  {z | 0 ≤ z ∧ (changedIncidence H y).map (Int.castRingHom ℝ) *ᵥ z = 0 ∧
    ∀ X, ∀ e ∈ cut H X, 0 ≤ q H X e z}

/-- Lemma M.2. Commodity e can use the two orientations of each other edge f.
The forward orientation runs from the left end of f to the right end. -/
structure CommodityArc (m : ℕ) where
  e : Fin m
  f : {j : Fin m // j ≠ e}
  forward : Bool
  deriving Fintype

/-- Lemma M.2. Net outflow at v for commodity e, counting each oriented arc separately. -/
def netOutflow (a : CommodityArc m → ℝ) (e : Fin m) (v : Fin n) : ℝ :=
  ∑ i with i.e = e,
    let u := H.left i.f
    let w := H.right i.f
    let tail := if i.forward then u else w
    let head := if i.forward then w else u
    (if v = tail then a i else 0) - (if v = head then a i else 0)

/-- Lemma M.2. In K̂ each commodity e sends zₑ units between its ends, with capacity
z_f on each orientation of f ≠ e. -/
def extendedCone (y : Fin m → ℤ) : Set ((Fin m → ℝ) × (CommodityArc m → ℝ)) :=
  {p | let z := p.1
       let a := p.2
       0 ≤ z ∧ (changedIncidence H y).map (Int.castRingHom ℝ) *ᵥ z = 0 ∧
       0 ≤ a ∧ (∀ i, a i ≤ z i.f) ∧
       ∀ e v, netOutflow H a e v =
         (if v = H.left e then z e else 0) - (if v = H.right e then z e else 0)}

/-- Lemma M.2. The columns in equality form index z, the flows and one slack per arc. -/
abbrev Columns (m : ℕ) := Fin m ⊕ CommodityArc m ⊕ CommodityArc m

/-- Lemma M.2. A ternary matrix with zero right-hand side describes exactly K̂
with nonnegative capacity slacks. The constant C is uniform in the graph and y. -/
def EqualityForm (y : Fin m → ℤ) (C : ℕ) : Prop :=
  ∃ (r : ℕ) (A : Matrix (Fin r) (Columns m) ℤ),
    r ≤ C * (m^2 + m * n) ∧ Fintype.card (Columns m) ≤ C * m^2 ∧
    (∀ i j, A i j ∈ ({0, 1, -1} : Set ℤ)) ∧
    ∀ (z : Fin m → ℝ) (a s : CommodityArc m → ℝ),
      let x := Sum.elim z (Sum.elim a s)
      (0 ≤ x ∧ A.map (Int.castRingHom ℝ) *ᵥ x = 0) ↔
        (z, a) ∈ extendedCone H y ∧ ∀ i, s i = z i.f - a i

end SignedFlows

/-- Lemmas M.3 and M.5. Only explicit `SolverPlan.solve` transitions consume stages.
The time and register bounds also cover the controller's own arithmetic.
A plan may finish with stages left. -/
inductive SolverPlan : ℕ → Type where
  | done {r : ℕ} (out : Value) : SolverPlan r
  | solve {r : ℕ} (request : Value) (rest : Value → SolverPlan r) : SolverPlan (r + 1)

/-- Lemmas M.3 and M.5. Each stage must admit a solution, and every legal reply
must advance the mathematical state. Only a terminal state can supply the result. -/
def SolverPlan.Valid {S : Type} (solve : Value → Cost → Value → Prop)
    (advance : S → Value → Value → S → Prop) (finish : S → Value → Prop) :
    {r : ℕ} → SolverPlan r → S → Prop
  | _, .done out, state => finish state out
  | _, .solve request rest, state =>
    (∃ a reply, solve request a reply) ∧
    ∀ a reply, solve request a reply →
      ∃ next, advance state request reply next ∧ Valid solve advance finish (rest reply) next

/-- Lemmas M.3 and M.5. The controller returns `(true, out)` or `(false, (saved, request))`.
Each request must admit a legal reply. For every such reply the controller resumes on
`(saved, reply)`. Each branch pays for the runs, requests, replies and new pairs. -/
def SolverPlan.Realized (controller : ICode) (solve : Value → Cost → Value → Prop) :
    {r : ℕ} → SolverPlan r → RunSpec
  | _, .done out, x, post =>
    ∃ t, IExec controller x t (.pair (.bit true) out) ∧ t.calls = 0 ∧ post t out
  | _, .solve request rest, x, post =>
    ∃ t saved, IExec controller x t (.pair (.bit false) (.pair saved request)) ∧ t.calls = 0 ∧
      (∃ a reply, solve request a reply) ∧ ∀ a reply, solve request a reply →
        Realized controller solve (rest reply) (.pair saved reply) fun b out ↦
          post (t.join ((a.join (.formPair saved reply)).join b)) out

/-- Lemmas M.3 and M.5. The fixed solver can serve each request reachable after
any sequence of legal replies, including choices different from its own. -/
def SolverPlan.Served (solve run : Value → Cost → Value → Prop) :
    {r : ℕ} → SolverPlan r → Prop
  | _, .done _ => True
  | _, .solve request rest =>
    (∃ t reply, run request t reply) ∧
    ∀ a reply, solve request a reply → Served solve run (rest reply)

/-- Lemmas M.3 and M.5. The same plan and controller work both for arbitrary legal
replies and for replies computed by the fixed solver. In the latter case charge the
argument pair, the entire oracle-free execution and the usual request and reply cost.
The per-request condition `check` applies to the solver's own cost and output. -/
def chargedStages {S : Type} (controller : ICode) (solver : Program) (data : Value)
    (solve check : Value → Cost → Value → Prop) (advance : S → Value → Value → S → Prop)
    (finish : S → Value → Prop) (limit : ℕ) (initial : S) (input : Value)
    (oraclePost post : Cost → Value → Prop) : Prop :=
  let run := fun request cost reply ↦
    ∃ a t, solve request a reply ∧ solver.Exec (.pair data request) t reply ∧ t.calls = 0 ∧
      check request t reply ∧ cost = a.join ((Cost.formPair data request).join t)
  ∃ plan : SolverPlan limit,
    plan.Valid solve advance finish initial ∧ plan.Realized controller solve input oraclePost ∧
    plan.Served solve run ∧ plan.Realized controller run input post

namespace SignedFlows

variable (H : SignedGraph (Fin n) (Fin m))

/-- Lemma M.3. The indicator 𝟙_F of the edges to flip. -/
def indicator (F : Finset (Fin m)) : Fin m → ℤ := fun e ↦ if e ∈ F then 1 else 0

/-- Lemmas M.3–M.4. The change is nonzero and attains the least cost per flipped edge.
The ratios are rational since the costs and changes are integral. -/
def Improvement (c y : Fin m → ℤ) (F : Finset (Fin m)) : Prop :=
  F.Nonempty ∧ Change H y (indicator F) ∧
  ∃ vStar : ℚ, vStar < 0 ∧
    (↑(changedCost c y ⬝ᵥ indicator F) : ℚ) = F.card * vStar ∧
    IsLeast {v : ℚ | ∃ z, Change H y z ∧ z ≠ 0 ∧
      v = (↑(changedCost c y ⬝ᵥ z) : ℚ) / ↑(∑ e, |z e|)} vStar

/-- Lemma M.3. Maximize cᵀx under Ax = b and x ≥ 0. The first bit identifies the payload.
A true tag carries any primal and dual optima. Only the request is width-limited here.
The bound on computed replies is imposed separately in `improvementStep`.
After a false tag, the second bit is false for infeasibility and true for unboundedness. -/
def linearProgram (width : ℕ) (request : Value) (t : Cost) (reply : Value) : Prop :=
  request.width ≤ width ∧ t = .answer request reply ∧
  ∃ (r k : ℕ) (A : Matrix (Fin r) (Fin k) ℤ) (b : Fin r → ℤ) (c : Fin k → ℤ),
    (∀ i j, A i j ∈ ({0, 1, -1} : Set ℤ)) ∧
    request = .pair (.integerMatrix A) (.pair (.integerVector b) (.integerVector c)) ∧
    let feasible := fun x : Fin k → ℚ ↦ 0 ≤ x ∧ overQ A *ᵥ x = fun i ↦ (b i : ℚ)
    let cost := fun j ↦ (c j : ℚ)
    (reply = .pair (.bit false) (.bit false) ∧ ¬ ∃ x, feasible x) ∨
    (reply = .pair (.bit false) (.bit true) ∧ ∀ M : ℚ, ∃ x, feasible x ∧ M < cost ⬝ᵥ x) ∨
    ∃ (x : Fin k → ℚ) (p : Fin r → ℚ), reply = .pair (.bit true) (.pair (.rats x) (.rats p)) ∧
      feasible x ∧ cost ≤ (overQ A)ᵀ *ᵥ p ∧ cost ⬝ᵥ x = (fun i ↦ (b i : ℚ)) ⬝ᵥ p

/-- Lemma M.3. For a legal ternary LP, read the row count from A and the column
count from c, even when A has no rows. Only the bit bound uses the request width. -/
def LPBound (d e : ℕ) (request : Value) (t : Cost) (reply : Value) : Prop :=
  match request with
  | .pair (.vec r _) (.pair _ (.vec k _)) =>
    t.time ≤ (r + k + 2)^d ∧ max t.bits reply.width ≤ (r + k + request.width + 2)^e
  | _ => False

/-- Lemma M.3. Input P_H, b, c and the current y. The two nonzero entries of each
column give the ends and their signs, and the vectors supply both dimensions. -/
def stepInput (b : Fin n → ℤ) (c y : Fin m → ℤ) : Value :=
  .pair (.integerMatrix H.incidence)
    (.pair (.integerVector b) (.pair (.integerVector c) (.integerVector y)))

/-- Lemma M.3. A true bit announces optimality. A false bit precedes the mask of F. -/
def StepReply (b : Fin n → ℤ) (c y : Fin m → ℤ) (out : Value) : Prop :=
  (out = .bit true ∧ Optimal H b c y) ∨
  (¬ Optimal H b c y ∧ ∃ F, out = .pair (.bit false) (.mask F) ∧ Improvement H c y F)

/-- Lemma M.3. The initial optimization and the successive tests of the optimal face.
Keep the support of the latest feasible solution, including after a refused pin. -/
inductive StepState (m : ℕ) where
  | initial
  | optimal
  | face (value : ℚ) (tested : ℕ) (pins support : Finset (Fin m))

/-- Lemma M.3. Project onto `points`, negate `cost` and pass `none` or the projected primal point
to `next`. `linearProgram` checks ternarity, infeasibility claims and primal and dual optima. -/
def projectedLP (request reply : Value) (points : Set (Fin m → ℚ))
    (cost : (Fin m → ℚ) → ℚ) (next : Option (Fin m → ℚ) → Prop) : Prop :=
  ∃ (r k : ℕ) (A : Matrix (Fin r) (Fin k) ℤ) (b : Fin r → ℤ) (c : Fin k → ℤ)
      (j : Fin m ↪ Fin k),
    request = .pair (.integerMatrix A) (.pair (.integerVector b) (.integerVector c)) ∧
    let feasible := {x : Fin k → ℚ | 0 ≤ x ∧ overQ A *ᵥ x = fun i ↦ (b i : ℚ)}
    (fun x ↦ x ∘ j) '' feasible = points ∧
    (∀ x ∈ feasible, (fun i ↦ (c i : ℚ)) ⬝ᵥ x = -cost (x ∘ j)) ∧
    ((reply = .pair (.bit false) (.bit false) ∧ next none) ∨
      ∃ (x : Fin k → ℚ) (p : Fin r → ℚ),
        reply = .pair (.bit true) (.pair (.rats x) (.rats p)) ∧ next (some (x ∘ j)))

/-- Lemma M.3. First optimize on the unit slice. A negative optimum permits at most
one test per edge, each imposing the retained pins and the new pin on the optimal face. -/
def lpStep (c y : Fin m → ℤ) (state : StepState m) (request reply : Value)
    (next : StepState m) : Prop :=
  let slice := {z : Fin m → ℚ | (fun i ↦ (z i : ℝ)) ∈ K H y ∧ ∑ i, z i = 1}
  let cost := fun z : Fin m → ℚ ↦ (fun i ↦ (changedCost c y i : ℚ)) ⬝ᵥ z
  let supp := fun z : Fin m → ℚ ↦ Finset.univ.filter fun i ↦ z i ≠ 0
  match state with
  | .initial =>
    projectedLP request reply slice cost fun
      | none => next = .optimal
      | some z => next = if cost z < 0 then .face (cost z) 0 ∅ (supp z) else .optimal
  | .face v i pins support =>
    ∃ e : Fin m, e.val = i ∧
      projectedLP request reply {z ∈ slice | cost z = v ∧ ∀ j ∈ insert e pins, z j = 0}
        (fun _ ↦ 0) fun
          | none => next = .face v (i + 1) pins support
          | some z => next = .face v (i + 1) (insert e pins) (supp z)
  | .optimal => False

/-- Lemma M.3. On the optimal face the controller may return the latest feasible
support whenever it meets `StepReply`. The initial state has no answer. -/
def stepResult (state : StepState m) (out : Value) : Prop :=
  match state with
  | .initial => False
  | .optimal => out = .bit true
  | .face _ _ _ support => out = .pair (.bit false) (.mask support)

end SignedFlows

namespace VertexLengths

variable {V E G : Type} [AddCommGroup G] {k : ℕ}

/-- Section M.4. The covering graph Γ̃ has one copy of each arc for each starting
group element. Its endpoints record the accumulated label, so no arc label is needed. -/
def cover (Γ : GainMultidigraph V E G) : GainMultidigraph (V × G) (E × G) Unit where
  tail i := (Γ.tail i.1, i.2)
  head i := (Γ.head i.1, i.2 + Γ.gain i.1)
  gain _ := ()

/-- Section M.4. A list of simple cycles of nonzero label, each with positive mass.
Positions distinguish repetitions. -/
structure CycleList (Γ : GainMultidigraph V E G) where
  count : ℕ
  C : Fin count → SimpleCycle Γ
  nonzero : ∀ i, (C i).gain ≠ 0
  mass : Fin count → ℝ
  positive : ∀ i, 0 < mass i

namespace CycleList

variable {Γ : GainMultidigraph V E G} (L : CycleList Γ)

/-- Section M.4. The load at v adds the mass at each position whose cycle uses v. -/
def load (v : V) : ℝ := ∑ i with v ∈ (L.C i).verts, L.mass i

/-- Section M.4. Each surviving occurrence comes from a different original position,
with at most its original mass. Omitted positions have been reduced to mass zero. -/
def Sublist (S : CycleList Γ) : Prop :=
  ∃ j : Fin L.count ↪ Fin S.count, ∀ i, L.C i = S.C (j i) ∧ L.mass i ≤ S.mass (j i)

/-- Equation (M.1). The union of the vertex sets of the members with positive mass. -/
def vertices : Set V := {v | ∃ i, v ∈ (L.C i).verts}

end CycleList

/-- Lemma M.5. Dijkstra stores a path for each settled vertex, and none elsewhere.
Candidates for an unsettled v are the empty path at the source s and the extensions
of settled paths by one arc into v. -/
def Candidate (D : GainMultidigraph V E Unit) (s : V) (paths : V → Option (List E))
    (v : V) (p : List E) : Prop :=
  paths v = none ∧ ((v = s ∧ p = []) ∨
    ∃ e q, D.head e = v ∧ paths (D.tail e) = some q ∧ p = q ++ [e])

/-- Lemma M.5. Settle a vertex of least tentative distance. Taking the minimum
over all candidates at once allows any tie breaking. -/
def settle (D : GainMultidigraph V E Unit) (len : E → ℚ) (s : V)
    (paths next : V → Option (List E)) : Prop :=
  ∃ v p, Candidate D s paths v p ∧
    (∀ u q, Candidate D s paths u q → (p.map len).sum ≤ (q.map len).sum) ∧
    next = Function.update paths v (some p)

/-- Lemma M.5. A single run of Dijkstra starts with no settled vertices and
repeats the minimum-distance step until there are no more candidates. -/
def DijkstraRun (D : GainMultidigraph V E Unit) (len : E → ℚ) (s : V)
    (paths : V → Option (List E)) : Prop :=
  Relation.ReflTransGen (settle D len s) (fun _ ↦ none) paths ∧
    ∀ v p, ¬ Candidate D s paths v p

/-- Lemma M.5. One row of the settled table, indexed by copies of u. Starting
at the given source, the arc indices uniquely determine their lifts. -/
def pathRow (group : Fin k ≃ G) (paths : Fin n × G → Option (List (Fin m × G)))
    (u : Fin n) : Value :=
  .vec k fun i ↦
    match paths (u, group i) with
    | none => .pair (.bit false) (.bit false)
    | some p => .pair (.bit true) (.ofList (fun j ↦ .idx j.1.val) p)

/-- Lemma M.5. One request supplies nonnegative vertex lengths y. One round runs
Dijkstra on Γ̃ once from each (v,0), keeping the paths to the copies of v in table
order. Each entry starts with a reachability bit. A true tag carries the arc indices,
possibly an empty list. The source determines their lift. A false tag has a dummy bit. -/
def dijkstraRound (group : Fin k ≃ G) (Γ : NetworkOpt.Digraph G n m) (w : Fin m → ℚ)
    (a₀ : ℚ) (request : Value) (t : Cost) (reply : Value) : Prop :=
  t = .answer request reply ∧
  ∃ (y : Fin n → ℚ) (paths : Fin n → Fin n × G → Option (List (Fin m × G))),
    request = .rats y ∧ 0 ≤ y ∧
    (∀ v, DijkstraRun (cover Γ) (fun j ↦ Toll.arcLength Γ w a₀ y j.1) (v, 0) (paths v)) ∧
    reply = .vec n fun v ↦ pathRow group (paths v) v

/-- Lemma M.5. Internally, number all vertices and arcs of the cover by the product
order. Store the settled bit and the lifted arc indices at each vertex. An unsettled
vertex has an empty list. Only the reply drops the group indices of the arcs. -/
def pathTable (group : Fin k ≃ G) (paths : Fin n × G → Option (List (Fin m × G))) : Value :=
  .vec (n * k) fun i ↦
    let (u, j) := finProdFinEquiv.symm i
    let p := paths (u, group j)
    .pair (.bit p.isSome)
      (.ofList (fun e ↦ .idx (finProdFinEquiv (e.1, group.symm e.2)).val) (p.getD []))

/-- Lemma M.5. The initializer retains the search input and settles the source.
The test detects a nonempty frontier, the update settles one further vertex and
the last program projects the source row of the final table. -/
structure DijkstraCode where
  init : ICode
  test : ICode
  update : ICode
  project : ICode

/-- Lemma M.5. Read n from the vector of vertex lengths. -/
def sourceCount : ICode := .rational (.comp (.prim .snd) (.prim .len))

/-- Lemma M.5. The request is the vector of n lengths. Tabulate one row per source,
running the same search on ((original input, lengths), v) for the source (v, 0).
The tabulation charges the length computation and all n searches. -/
def dijkstraSearches (search : DijkstraCode) : Program :=
  .tab (.code sourceCount) (.comp (.code search.init)
    (.comp (.whileLoop (.code search.test) (.code search.update)) (.code search.project)))

/-- Lemma M.5. The executed states contain the full settled table. Each true test
is followed by a minimum-distance settlement on that table. The final test finds
no candidate. The costs are those of the two compositions and `Program.Exec.whileLoop`. -/
def DijkstraCode.Search (search : DijkstraCode) (group : Fin k ≃ G)
    (Γ : NetworkOpt.Digraph G n m) (len : Fin m → ℚ) (data : Value) (v : Fin n)
    (t : Cost) (row : Value) : Prop :=
  let x := Value.pair data (.idx v.val)
  let dist := fun j : Fin m × G ↦ len j.1
  ∃ (r : ℕ) (paths : ℕ → Fin n × G → Option (List (Fin m × G)))
      (first last read : Cost) (tests steps : Fin r → Cost),
    let state := fun i ↦ Value.pair x (pathTable group (paths i))
    IExec search.init x first (state 0) ∧
    settle (cover Γ) dist (v, 0) (fun _ ↦ none) (paths 0) ∧
    (∀ i : Fin r, IExec search.test (state i.val) (tests i) (.bit true) ∧
      IExec search.update (state i.val) (steps i) (state (i.val + 1)) ∧
      settle (cover Γ) dist (v, 0) (paths i.val) (paths (i.val + 1))) ∧
    IExec search.test (state r) last (.bit false) ∧
    (∀ u p, ¬ Candidate (cover Γ) (v, 0) (paths r) u p) ∧
    IExec search.project (state r) read row ∧ row = pathRow group (paths r) v ∧
    t = first.join (((Cost.many fun i ↦ (tests i).join (steps i)).join last).join read)

/-- Lemma M.5. Decompose the charged tabulation into the count and one settling
loop per source, with the same request, cost and reply as the executed round. -/
def DijkstraCode.Round (search : DijkstraCode) (group : Fin k ≃ G)
    (Γ : NetworkOpt.Digraph G n m) (w : Fin m → ℚ) (a₀ : ℚ) (input request : Value)
    (t : Cost) (reply : Value) : Prop :=
  let data := Value.pair input request
  ∃ (y : Fin n → ℚ) (count : Cost) (costs : Fin n → Cost) (rows : Fin n → Value),
    request = .rats y ∧ IExec sourceCount data count (.idx n) ∧
    (∀ v, search.Search group Γ (Toll.arcLength Γ w a₀ y) data v (costs v) (rows v)) ∧
    t = count.join (.many costs) ∧ reply = .vec n rows

/-- Lemma M.5. A true bit selects rational vertex lengths. A false bit selects the
list of cycles, each given by its arc indices in traversal order. -/
def WeightsReply (Γ : NetworkOpt.Digraph G n m) (w : Fin m → ℚ) (a₀ : ℚ)
    («Π» : ℕ) (out : Value) : Prop :=
  (∃ y, out = .pair (.bit true) (.rats y) ∧ Charges Γ w a₀ (4 * «Π») y) ∨
  ∃ C : Fin (4 * «Π» * n) → SimpleCycle Γ,
    out = .pair (.bit false) (.vec (4 * «Π» * n) fun i ↦
      .ofList (fun j ↦ .idx j.val) (C i).arcs) ∧ CheapCycles Γ w a₀ C

/-- Lemma M.5. The stored occurrences determine the current multiplicative weights.
The second state remembers lengths certified by the last round. -/
inductive RoundState (Γ : NetworkOpt.Digraph G n m) where
  | search (cycles : List (SimpleCycle Γ))
  | charged (y : Fin n → ℚ)

/-- Lemma M.5. Start at one and double once per stored occurrence through v. -/
def roundLengths {Γ : NetworkOpt.Digraph G n m} («Π» : ℕ) (cycles : List (SimpleCycle Γ)) :
    Fin n → ℚ :=
  let u := fun v ↦ (2 : ℚ) ^ cycles.countP (fun C ↦ decide (v ∈ C.verts))
  fun v ↦ 4 * «Π» * u v / ∑ x, u x

/-- Lemma M.5. A short walk to a different copy of the source in this round's table. -/
def shortWalk (group : Fin k ≃ G) (len : Fin m → ℚ) (reply : Value)
    (p : List (Fin m)) : Prop :=
  ∃ (rows : Fin n → Fin k → Value) (v : Fin n) (i : Fin k),
    reply = .vec n (fun u ↦ .vec k (rows u)) ∧ group i ≠ 0 ∧
    rows v i = .pair (.bit true) (.ofList (fun e ↦ .idx e.val) p) ∧ (p.map len).sum < 1

/-- Lemma M.5. Certify the current lengths or split a short closed walk. Removing closed
subwalks preserves arc order (`C.arcs.Sublist p`). `CycleList.Sublist` allows smaller masses. -/
def roundStep (group : Fin k ≃ G) (Γ : NetworkOpt.Digraph G n m) (w : Fin m → ℚ)
    (a₀ : ℚ) («Π» : ℕ) (state : RoundState Γ) (request reply : Value)
    (next : RoundState Γ) : Prop :=
  match state with
  | .charged _ => False
  | .search cycles =>
    let y := roundLengths «Π» cycles
    let short := shortWalk (n := n) group (Toll.arcLength Γ w a₀ y) reply
    request = .rats y ∧
      ((next = .charged y ∧ ¬ ∃ p, short p) ∨
        ∃ p, ∃ C : SimpleCycle Γ, short p ∧ C.gain ≠ 0 ∧ C.arcs.Sublist p ∧
          next = .search (C :: cycles))

/-- Lemma M.5. Return the certified lengths, or the full list of stored cycles.
The empty graph needs no searches. -/
def roundResult {Γ : NetworkOpt.Digraph G n m} («Π» : ℕ) (state : RoundState Γ)
    (out : Value) : Prop :=
  match state with
  | .charged y => out = .pair (.bit true) (.rats y)
  | .search cycles =>
    if n = 0 then out = .pair (.bit true) (.rats (0 : Fin n → ℚ))
    else cycles.length = 4 * «Π» * n ∧
      out = .pair (.bit false) (.ofList (fun C ↦ .ofList (fun j ↦ .idx j.val) C.arcs) cycles)

/-- Lemma M.6. A–B paths may meet A or B internally. Both endpoints count toward vertex loads. -/
def FromTo (A B : Finset V) {Γ : GainMultidigraph V E Unit} (Q : ArcPath Γ) : Prop :=
  Q.start ∈ A ∧ Q.finish ∈ B

/-- Lemma M.7. A selection of s pairwise vertex-disjoint members of the list. -/
def CycleList.ContainsDisjoint {Γ : GainMultidigraph V E G} (L : CycleList Γ) (s : ℕ) : Prop :=
  ∃ j : Fin s ↪ Fin L.count, Pairwise fun i i' ↦ Disjoint (L.C (j i)).verts (L.C (j i')).verts

end VertexLengths

open SignedFlows

/-- Lemma M.1 (The cone of changes). At a feasible y the vectors satisfying the
nonnegativity, kernel and cut constraints are exactly the nonnegative real
combinations of changes at y. -/
theorem coneOfChanges {n m : ℕ} (H : SignedGraph (Fin n) (Fin m)) (hH : Loopless H)
    (b : Fin n → ℤ) (y : Fin m → ℤ) (hy : Feasible H b y) :
    K H y = (PointedCone.hull ℝ {x : Fin m → ℝ |
      ∃ z, Change H y z ∧ x = fun e ↦ (z e : ℝ)} : Set (Fin m → ℝ)) := by
  sorry

/-- Lemma M.2 (A ternary extended formulation). Projecting K̂ onto z gives K.
With slacks, a homogeneous ternary equality system suffices, with O(m² + mn) rows
and O(m²) columns, where n is the number of vertices of H. -/
theorem ternaryExtendedFormulation :
    ∃ C : ℕ, ∀ {n m : ℕ} (H : SignedGraph (Fin n) (Fin m)), Loopless H →
      ∀ (b : Fin n → ℤ) (y : Fin m → ℤ), Feasible H b y →
        Prod.fst '' extendedCone H y = K H y ∧ EqualityForm H y C := by
  sorry

/-- Lemma M.3 (Improvement step). Given feasible y, decide optimality or find a
change with least, negative normalized cost. At most m + 1 ternary linear programs
are needed. The controller handles arbitrary optima, allowing their width in its
register bound. With the fixed solver on `start request`, total time includes all LP
computations and both reply and register widths are bounded from the original input.
Each LP also satisfies `LPBound` in its own dimensions with the same uniform exponents. -/
theorem improvementStep :
    ∃ (program lp : ICode) (d e f : ℕ), ∀ {n m : ℕ} (H : SignedGraph (Fin n) (Fin m)),
      Loopless H → ∀ (b : Fin n → ℤ) (c y : Fin m → ℤ), Feasible H b y →
        let input := start (stepInput H b c y)
        let width := (n + m + input.width + 2)^f
        -- The request contains the entire LP. Pairing it with the index and register
        -- units gives `start request`, even when the matrix and both vectors are empty.
        chargedStages program (.code lp) (.pair (.idx 1) (.rat 1))
          (linearProgram width) (LPBound d e) (lpStep H c y) stepResult (m + 1) .initial input
          (fun t out ↦ t.time ≤ (n + m + 2)^d ∧ t.bits ≤ (n + m + input.width + t.seen + 2)^e ∧
            StepReply H b c y out) fun t out ↦
            t.time ≤ (n + m + 2)^d ∧ t.seen ≤ width ∧ t.bits ≤ (n + m + input.width + 2)^e ∧
            StepReply H b c y out := by
  sorry

/-- Lemma M.4 (Number of improvements). From feasible y₀, flip any improvement
from Lemma M.3 until the first optimum. This takes at most 2m⁴ flips for
m ≥ 2 and at most one for m = 1. The sequence after stopping is immaterial. -/
theorem numberOfImprovements {n m : ℕ} (H : SignedGraph (Fin n) (Fin m)) (hH : Loopless H)
    (b : Fin n → ℤ) (c : Fin m → ℤ) (y : ℕ → Fin m → ℤ) (h₀ : Feasible H b (y 0))
    (step : ∀ t, (∀ j ≤ t, ¬ Optimal H b c (y j)) →
      ∃ F, Improvement H c (y t) F ∧ y (t + 1) = flip (y t) (indicator F)) :
    ∃ T : ℕ, Optimal H b c (y T) ∧ (∀ t < T, ¬ Optimal H b c (y t)) ∧
      (2 ≤ m → T < 2 * m^4 + 1) ∧ (m = 1 → T ≤ 1) := by
  sorry

open VertexLengths

/-- Lemma M.5 (Multiplicative weights). Return nonnegative vertex lengths of sum at most 4Π
that give every simple cycle of nonzero label length at least one, or return 4Πn simple cycles
of nonzero label, each of original weight below a₀. Counting repetitions, each vertex occurs
fewer than 3n times. Each of at most 4Πn rounds runs n Dijkstra searches on Γ̃. The bounds cover
the controller and each reachable round for any tie breaking, and the full run with the fixed
search program. The input gives Π as an index, the graph with rational weights, the group table
and the rational scale a₀. Here m counts arcs and k is the group order. The work bound uses Π
and the register width bound uses its binary length. -/
theorem multiplicativeWeights :
    ∃ (program : ICode) (search : DijkstraCode) (d e : ℕ), ∀ (g «Π» : ℕ), 1 ≤ «Π» →
      ∀ {n m k : ℕ} (G : Type) [AddCommGroup G] (group : Fin k ≃ G),
        k ≤ g → ∀ (Γ : NetworkOpt.PricedGraph G n m) (a₀ : IP.Fractions 1),
          Γ.D.Loopless → 0 ≤ Γ.price.val → 0 < a₀.val 0 →
          let input := start (.pair (.idx «Π») (.pair (.pricedGraph group Γ) (.fractions a₀)))
          let s := n + m + k + «Π»
          let post := fun (t : Cost) out ↦
            t.time ≤ (s + 2)^d ∧ t.bits ≤ (n + m + k + «Π».size + input.width + 2)^e ∧
            WeightsReply Γ.D Γ.price.val (a₀.val 0) «Π» out
          -- Only y varies. Each round also needs the graph, weights, table and scale in `input`.
          -- The first `post` covers the controller for all legal replies. The second also charges
          -- the fixed search on its own run. Replies carry only bits and arc indices, so their
          -- register width is zero, but `Cost.answer` still charges for their words.
          chargedStages program (dijkstraSearches search) input
            (dijkstraRound group Γ.D Γ.price.val (a₀.val 0))
            (fun request t reply ↦
              t.time ≤ (s + 2)^d ∧ t.bits ≤ (n + m + k + «Π».size + input.width + 2)^e ∧
              search.Round group Γ.D Γ.price.val (a₀.val 0) input request t reply)
            (roundStep group Γ.D Γ.price.val (a₀.val 0) «Π») (roundResult «Π»)
            (4 * «Π» * n) (.search []) input post post := by
  sorry

/-- Lemma M.6 (Integral paths). In a finite digraph with nonnegative arc weights, take disjoint A, B
and k ≥ 1. A–B paths may meet either set internally. With positive masses totaling ≥ k, loads ≤ 1
and each weight < ω, they yield k vertex-disjoint A–B paths of total weight < kω. Trimming at the
first visit to B and last prior visit to A preserves disjointness without raising loads or costs. -/
theorem integralPaths {V E : Type} [Fintype V] [Fintype E] (Γ : GainMultidigraph V E Unit)
    (w : E → ℝ) (hw : 0 ≤ w) (A B : Finset V) (hAB : Disjoint A B)
    (k : ℕ) (hk : 1 ≤ k) (ω : ℝ) {r : ℕ} (Q : Fin r → ArcPath Γ) (θ : Fin r → ℝ)
    (hQ : ∀ i, FromTo A B (Q i)) (hθ : ∀ i, 0 < θ i) (hmass : (k : ℝ) ≤ ∑ i, θ i)
    (hload : ∀ v, (∑ i with v ∈ (Q i).toWalk.verts, θ i) ≤ 1)
    (hweight : ∀ i, ((Q i).arcs.map w).sum < ω) :
    ∃ paths : ArcLinkage Γ k, (∀ i, FromTo A B (paths.path i)) ∧
      (∑ i, ((paths.path i).arcs.map w).sum) < k * ω := by
  sorry

/-- Lemma M.7 (Certified cheap surviving subgraphs). For 1 ≤ s ≤ cdl + 1, a list of mass at
least Pₛ and load at most one, with each cycle cheaper than a₀, contains s vertex-disjoint
cycles or certifies a subgraph of weight at most F₀a₀. After each deletion of at most cdl
vertices, that subgraph contains a cycle of nonzero label. -/
theorem certifiedCheapSurvivingSubgraphs {V E G : Type} [Fintype V] [Fintype E]
    [AddCommGroup G] [Fintype G] (Γ : GainMultidigraph V E G) (hΓ : Γ.Loopless)
    (g cdl : ℕ) (hg : 2 ≤ g) (hG : Fintype.card G ≤ g) (hdl : 1 ≤ cdl)
    (w : E → ℝ) (hw : 0 ≤ w) (a₀ : ℝ) (s : ℕ) (hs : 1 ≤ s) (hs' : s ≤ cdl + 1)
    (L : CycleList Γ) (hcheap : ∀ i, ((L.C i).arcs.map w).sum < a₀)
    (hmass : (P g cdl s : ℝ) ≤ ∑ i, L.mass i) (hload : ∀ v, L.load v ≤ 1) :
    L.ContainsDisjoint s ∨ SurvivingSubgraph Γ w a₀ g cdl := by
  sorry

/-- Equation (M.1) (Two disjoint heavy parts), in the proof of Lemma M.7.
Under the lemma's hypotheses with s ≥ 2 and induction at s − 1 on sublists,
either the conclusion already holds or no two sublists with disjoint vertex
unions both have mass at least P_{s−1}. The latter is the standing assumption
in the return-path argument. -/
theorem noTwoHeavySublists {V E G : Type} [Fintype V] [Fintype E]
    [AddCommGroup G] [Fintype G] (Γ : GainMultidigraph V E G) (hΓ : Γ.Loopless)
    (g cdl : ℕ) (hg : 2 ≤ g) (hG : Fintype.card G ≤ g) (hdl : 1 ≤ cdl)
    (w : E → ℝ) (hw : 0 ≤ w) (a₀ : ℝ) (s : ℕ) (hs : 2 ≤ s) (hs' : s ≤ cdl + 1)
    (L : CycleList Γ) (hcheap : ∀ i, ((L.C i).arcs.map w).sum < a₀)
    (hmass : (P g cdl s : ℝ) ≤ ∑ i, L.mass i) (hload : ∀ v, L.load v ≤ 1)
    (ih : ∀ S : CycleList Γ, S.Sublist L → (P g cdl (s - 1) : ℝ) ≤ ∑ i, S.mass i →
      S.ContainsDisjoint (s - 1) ∨ SurvivingSubgraph Γ w a₀ g cdl) :
    (L.ContainsDisjoint s ∨ SurvivingSubgraph Γ w a₀ g cdl) ∨
    ¬ ∃ A B : CycleList Γ, A.Sublist L ∧ B.Sublist L ∧ Disjoint A.vertices B.vertices ∧
      (P g cdl (s - 1) : ℝ) ≤ (∑ i, A.mass i) ∧ (P g cdl (s - 1) : ℝ) ≤ ∑ i, B.mass i := by
  sorry

end GroupOptimization.DeltaModularIP
