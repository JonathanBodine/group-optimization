import Challenges.DeltaModularIP.Shared.Flows
import GroupOptimization.DeltaModularIP.Defs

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

/-- Lemmas M.3 and M.5. On every legal branch the controller must issue the requests
and return the result of the same valid plan within the stage bound. -/
def solverStages {S : Type} (controller : ICode) (solve : Value → Cost → Value → Prop)
    (advance : S → Value → Value → S → Prop) (finish : S → Value → Prop)
    (limit : ℕ) (initial : S) : RunSpec := fun input post ↦
  ∃ plan : SolverPlan limit, plan.Valid solve advance finish initial ∧
    plan.Realized controller solve input post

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

/-- Lemma M.3. The ternary LP projects exactly onto the prescribed set and maximizes
the negated cost. Pass infeasibility or the projected primal solution to the continuation. -/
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

/-- Lemma M.6. Paths go from A to B, including their endpoints in the load. -/
def FromTo (A B : Finset V) {Γ : GainMultidigraph V E Unit} (Q : ArcPath Γ) : Prop :=
  Q.start ∈ A ∧ Q.finish ∈ B

/-- Lemma M.7. A selection of s pairwise vertex-disjoint members of the list. -/
def CycleList.ContainsDisjoint {Γ : GainMultidigraph V E G} (L : CycleList Γ) (s : ℕ) : Prop :=
  ∃ j : Fin s ↪ Fin L.count, Pairwise fun i i' ↦ Disjoint (L.C (j i)).verts (L.C (j i')).verts

end VertexLengths
open SignedFlows
open Filter Topology Finset
open Shared.Flow

/-- Rational linear approximations preserve homogeneous integer equations exactly. -/
theorem coneOfChanges_aux_approx :
    ∃ T : ℕ → ℝ →ₗ[ℚ] ℚ, ∀ x : ℝ, Tendsto (fun k ↦ (T k x : ℝ)) atTop (𝓝 x) := by
  let b := Module.Free.chooseBasis ℚ ℝ
  choose r hr hlt hh using fun x : ℝ ↦
    Rat.denseRange_cast.exists_seq_strictMono_tendsto Rat.cast_mono x
  let T := fun k ↦ b.constr ℚ fun i ↦ r (b i) k
  refine ⟨T, fun x ↦ ?_⟩
  have hx : x ∈ Submodule.span ℚ (Set.range b) := by rw [b.span_eq]; trivial
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨i,rfl⟩ := hx
    simpa [T,Function.comp_def] using hh (b i)
  | zero => simp
  | add x y _ _ hx hy => simpa using hx.add hy
  | smul a x _ hx =>
    simp only [map_smul]
    simpa [Rat.smul_def] using hx.const_mul (a : ℝ)

def coneOfChanges_aux_darts (H : SignedGraph (Fin n) (Fin m)) (hH : Loopless H)
    (y : Fin m → ℤ) (i : Fin m) : Dart (Fin n) :=
  ⟨(H.left i, decide ((H.ε i = 1) ↔ y i ≠ 1)),
   (H.right i, decide ((H.ε' i = 1) ↔ y i = 1)), hH i⟩

theorem coneOfChanges_aux_flux (H : SignedGraph (Fin n) (Fin m)) (hH : Loopless H)
    (y z : Fin m → ℤ) :
    Cone.flux (coneOfChanges_aux_darts H hH y) z = changedIncidence H y *ᵥ z := by
  funext v
  simp only [Cone.flux, Finset.sum_apply, zsmul_eq_mul, mulVec, dotProduct]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [mul_comm]
  rcases Int.units_eq_one_or (H.ε i) with a|a <;>
    rcases Int.units_eq_one_or (H.ε' i) with b|b <;>
    by_cases t : y i = 1 <;>
    simp [Values,Dart.val,atom,sgn,coneOfChanges_aux_darts,changedIncidence,
      SignedGraph.incidence,a,b,t] <;> split_ifs <;> norm_num

theorem coneOfChanges_aux_load (H : SignedGraph (Fin n) (Fin m)) (hH : Loopless H)
    (y z : Fin m → ℤ) (X : Finset (Fin n)) :
    Cone.load (coneOfChanges_aux_darts H hH y) z X = ∑ i ∈ cut H X, z i := by
  rw [cut, sum_filter]
  exact sum_congr rfl fun _ _ ↦ if_congr Iff.rfl rfl rfl

theorem coneOfChanges_aux_valid (H : SignedGraph (Fin n) (Fin m)) (hH : Loopless H)
    (y z : Fin m → ℤ) (hz : Change H y z) : (fun i ↦ (z i : ℝ)) ∈ K H y := by
  have h := Cone.binaryValid (coneOfChanges_aux_darts H hH y) z hz.1
    ((coneOfChanges_aux_flux H hH y z).trans hz.2)
  refine ⟨fun i ↦ by simpa using (Int.cast_le (R := ℝ)).mpr (h.nonneg i), ?_, fun X e he ↦ sub_nonneg.mpr ?_⟩
  · funext v
    have hh := congrFun hz.2 v
    simp only [mulVec,dotProduct, Pi.zero_apply] at hh
    simp only [mulVec,dotProduct, map_apply,Int.coe_castRingHom,Pi.zero_apply]
    exact_mod_cast hh
  · have hh := h.cut X e (mem_filter.mp he).2
    rw [coneOfChanges_aux_load] at hh
    simpa using (Int.cast_le (R := ℝ)).mpr hh

end GroupOptimization.DeltaModularIP
end
