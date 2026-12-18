import GroupOptimization.GroupConstrainedIP.OptimizationOverFlows

/-!
# Corollary 9.6. Flows, cycle packings, and matchings
-/

noncomputable section

namespace GroupOptimization

namespace Graphic.Packed

open GainGraphs Toll

variable {V E G : Type*} {D : GainMultidigraph V E G} [DecidableEq E] (Z : CyclePacking D)

/-- In Corollary 9.6 an arc mask describes all cycles of a packing. -/
def selected := (uses Z).toFinset

end Graphic.Packed

namespace NetworkOpt

open Graphic GainGraphs
open IP (evaluate)

/-- The flow problem of Corollary 9.6 has finite integral bounds and prescribed balances. -/
structure Flow (G : Type*) (n e : ℕ) extends PricedGraph G n e where
  lo : Fin e → ℤ
  hi : Fin e → ℤ
  balance : Fin n → ℤ
  target : G

namespace Flow

variable {G : Type*} {n e : ℕ} (P : Flow G n e)

/-- The linear arc cost of a flow in Corollary 9.6. -/
def cost := evaluate P.price.val

end Flow

namespace Packing

variable {G : Type*} {n e : ℕ} (P : Packing G n e)

/-- The cost of all selected arcs in the packing in Corollary 9.6. -/
def cost (S : Finset (Fin e)) := ∑ i ∈ S, P.price.val i

variable [AddCommGroup G]

/-- In Corollary 9.6 the selected arcs must form a packing of the prescribed gain. -/
def Feasible (S : Finset (Fin e)) :=
  ∃ Z : CyclePacking P.D, Packed.selected Z = S ∧ Z.totalGain = P.target

end Packing

/-- Corollary 9.6 numbers the two vertex classes separately and labels each indexed edge. -/
structure Bipartite (G : Type*) (l r e : ℕ) where
  first : Fin e → Fin l
  second : Fin e → Fin r
  price : IP.Fractions e
  gain : Fin e → G
  target : G

namespace Bipartite

variable {G : Type*} {l r e : ℕ} (P : Bipartite G l r e)

/-- Corollary 9.6 requires exactly one selected edge at each vertex on both sides. -/
def Perfect (S : Finset (Fin e)) :=
  (∀ v, ∃! i, i ∈ S ∧ P.first i = v) ∧
  (∀ v, ∃! i, i ∈ S ∧ P.second i = v)

/-- The matching cost in Corollary 9.6 sums all selected edge costs. -/
def cost (S : Finset (Fin e)) := ∑ i ∈ S, P.price.val i

variable [AddCommGroup G]

/-- A perfect matching of the prescribed total label in Corollary 9.6. -/
def Feasible (S : Finset (Fin e)) := P.Perfect S ∧ ∑ i ∈ S, P.gain i = P.target

end Bipartite

end NetworkOpt

namespace GroupSFM.Machine

open NetworkOpt

namespace Value

variable {G : Type*} [AddCommGroup G] {n e m : ℕ} (g : Fin m ≃ G)

/-- The balance vector, bounds and arc data of Corollary 9.6. -/
def boundedFlow (P : Flow G n e) :=
  pair (.integerVector P.balance) (.pair (.pair (.integerVector P.lo) (.integerVector P.hi))
    (.pair (.edgeData g P.D.tail P.D.head P.price P.D.gain) (.groupIndex g P.target)))

end Value

/-- The two vertex counts and indexed edges of Corollary 9.6. -/
def Value.perfectInput {G : Type*} [AddCommGroup G] {m l r e : ℕ}
    (g : Fin m ≃ G) (P : Bipartite G l r e) :=
  pair (.pair (.idx l) (.idx r))
    (.pair (.edgeData g P.first P.second P.price P.gain) (.groupIndex g P.target))

end GroupSFM.Machine

namespace GroupConstrainedIP

open NetworkOpt GroupSFM.Machine

/-- A feasible integral flow of the prescribed label in Corollary 9.6. -/
def BoundedFlow {G : Type} [AddCommGroup G] {n e : ℕ} (P : Flow G n e)
    (x : Fin e → ℤ) : Prop :=
  P.D.outflow x = P.balance ∧
  (∀ i, P.lo i ≤ x i ∧ x i ≤ P.hi i) ∧ IP.evaluate P.D.gain x = P.target

/-- A false bit with dummy false payload reports infeasibility in Corollary 9.6. A true bit
supplies a minimizer and an ignored auxiliary field. -/
def SolvesNetwork {X : Type} (enc : X → Value) (ok : X → Prop) (price : X → ℚ)
    (p : ICode) (c d N : ℕ) (input : Value) : Prop :=
  Runs p c d N input fun out ↦
    ((out = .pair (.bit false) (.bit false) ∧ ∀ x, ¬ ok x) ∨
     ∃ x aux, out = .pair (.bit true) (.pair (enc x) aux) ∧ ok x ∧
       ∀ y, ok y → price x ≤ price y)

section Reductions

open Graphic GainGraphs Finset Certificates

open scoped Classical

variable {G : Type} {n m e d l r : ℕ} {A : Type}

private def flowsCyclePackingsAndMatchings_aux_left (x : Fin (n+m) → A) (i : Fin n) := x (i.castAdd m)
private def flowsCyclePackingsAndMatchings_aux_right (x : Fin (n+m) → A) (i : Fin m) := x (i.natAdd n)

local notation "takeL" => flowsCyclePackingsAndMatchings_aux_left
local notation "takeR" => flowsCyclePackingsAndMatchings_aux_right

@[local simp] private theorem flowsCyclePackingsAndMatchings_aux_left_append (x : Fin n → A) (y : Fin m → A) :
    takeL (Fin.append x y) = x := funext (Fin.append_left x y)

@[local simp] private theorem flowsCyclePackingsAndMatchings_aux_right_append (x : Fin n → A) (y : Fin m → A) :
    takeR (Fin.append x y) = y := funext (Fin.append_right x y)

@[local simp] private theorem flowsCyclePackingsAndMatchings_aux_different (i : Fin n) (j : Fin m) :
    i.castAdd m ≠ j.natAdd n := fun h ↦ by
  have := congrArg Fin.val h
  simp at this
  omega

@[local simp] private theorem flowsCyclePackingsAndMatchings_aux_different' (i : Fin n) (j : Fin m) :
    j.natAdd n ≠ i.castAdd m := (flowsCyclePackingsAndMatchings_aux_different i j).symm

private def flowsCyclePackingsAndMatchings_aux_pad (c : IP.Fractions e) (d : ℕ) : IP.Fractions (e+d) where
  num := Fin.append c.num 0
  den := Fin.append c.den 1
  pos := by
    intro i
    induction i using Fin.addCases
    · simpa using c.pos _
    simp

local notation "padCost" => flowsCyclePackingsAndMatchings_aux_pad

@[local simp] private theorem flowsCyclePackingsAndMatchings_aux_pad_val (c : IP.Fractions e) (d : ℕ) :
    (padCost c d).val = Fin.append c.val 0 := by
  funext i
  induction i using Fin.addCases <;> simp [IP.Fractions.val, flowsCyclePackingsAndMatchings_aux_pad]

@[local simp] private theorem flowsCyclePackingsAndMatchings_aux_eval [AddCommGroup A] (g : Fin e → A)
    (x : Fin (e+d) → ℤ) :
    IP.evaluate (Fin.append g (0 : Fin d → A)) x = IP.evaluate g (takeL x) := by
  simp [IP.evaluate, flowsCyclePackingsAndMatchings_aux_left, Fin.sum_univ_add]

private theorem flowsCyclePackingsAndMatchings_aux_split (a : Fin e → Fin n) (b : Fin d → Fin n)
    (x : Fin (e+d) → ℤ) (u) :
    contribution (Fin.append a b) x u =
      contribution a (takeL x) u + contribution b (takeR x) u := by
  simp [contribution, flowsCyclePackingsAndMatchings_aux_left, flowsCyclePackingsAndMatchings_aux_right,
    Fin.sum_univ_add]

variable [AddCommGroup G]

/-- One private intermediate vertex per arc also turns each loop into a digon. -/
private def flowsCyclePackingsAndMatchings_aux_subdivide (P : Flow G n e) : Flow G (n+e) (e+e) where
  D := ⟨⟨Fin.append (fun i ↦ (P.D.tail i).castAdd e) (Fin.natAdd n),
    Fin.append (Fin.natAdd n) (fun i ↦ (P.D.head i).castAdd e)⟩, Fin.append P.D.gain 0⟩
  lo := Fin.append P.lo P.lo
  hi := Fin.append P.hi P.hi
  balance := Fin.append P.balance 0
  price := padCost P.price e
  target := P.target

local notation "subdivide" => flowsCyclePackingsAndMatchings_aux_subdivide

private theorem flowsCyclePackingsAndMatchings_aux_loopless (P : Flow G n e) : (subdivide P).D.Loopless := by
  simp only [ArcEndpoints.Loopless, flowsCyclePackingsAndMatchings_aux_subdivide, Fin.forall_fin_add,
    Fin.append_left, Fin.append_right]
  exact ⟨fun _ ↦ flowsCyclePackingsAndMatchings_aux_different _ _,
    fun _ ↦ flowsCyclePackingsAndMatchings_aux_different' _ _⟩

private theorem flowsCyclePackingsAndMatchings_aux_subBalance (P : Flow G n e) (x : Fin (e+e) → ℤ) :
    (subdivide P).D.outflow x = (subdivide P).balance ↔
      P.D.outflow (takeL x) = P.balance ∧ takeR x = takeL x := by
  simp only [flowsCyclePackingsAndMatchings_aux_subdivide, funext_iff, Fin.forall_fin_add,
    ArcEndpoints.outflow,
    Pi.sub_apply, flowsCyclePackingsAndMatchings_aux_split]
  simp [contribution, flowsCyclePackingsAndMatchings_aux_left, flowsCyclePackingsAndMatchings_aux_right,
    sub_eq_zero]
  intro hx
  simp only [hx]

private theorem flowsCyclePackingsAndMatchings_aux_subFeas (P : Flow G n e) (x : Fin (e+e) → ℤ) :
    BoundedFlow (subdivide P) x ↔ BoundedFlow P (takeL x) ∧ takeR x = takeL x := by
  rw [BoundedFlow, flowsCyclePackingsAndMatchings_aux_subBalance]
  have bound : (∀ i, (subdivide P).lo i ≤ x i ∧ x i ≤ (subdivide P).hi i) ↔
      (∀ i, P.lo i ≤ takeL x i ∧ takeL x i ≤ P.hi i) ∧
      (∀ i, P.lo i ≤ takeR x i ∧ takeR x i ≤ P.hi i) := by
    simp only [flowsCyclePackingsAndMatchings_aux_subdivide, Fin.forall_fin_add,
      flowsCyclePackingsAndMatchings_aux_left, flowsCyclePackingsAndMatchings_aux_right, Fin.append_left,
      Fin.append_right]
  rw [bound, BoundedFlow]
  by_cases h : takeR x = takeL x <;> simp [h, flowsCyclePackingsAndMatchings_aux_subdivide]

private def flowsCyclePackingsAndMatchings_aux_ones (S : Finset (Fin e)) : Fin e → ℤ :=
  fun i ↦ if i ∈ S then 1 else 0

private def flowsCyclePackingsAndMatchings_aux_chosen (x : Fin e → ℤ) := univ.filter fun i ↦ x i = 1

private def flowsCyclePackingsAndMatchings_aux_binary (x : Fin e → ℤ) := ∀ i, 0 ≤ x i ∧ x i ≤ 1

local notation "ones" => flowsCyclePackingsAndMatchings_aux_ones
local notation "chosen" => flowsCyclePackingsAndMatchings_aux_chosen
local notation "Binary" => flowsCyclePackingsAndMatchings_aux_binary

private theorem flowsCyclePackingsAndMatchings_aux_bin (S : Finset (Fin e)) : Binary (ones S) := by
  intro i
  unfold flowsCyclePackingsAndMatchings_aux_ones
  split <;> simp

private theorem flowsCyclePackingsAndMatchings_aux_recover {x : Fin e → ℤ} (h : Binary x) :
    ones (chosen x) = x := by
  funext i
  simp [flowsCyclePackingsAndMatchings_aux_ones, flowsCyclePackingsAndMatchings_aux_chosen]
  have := h i
  split <;> omega

private theorem flowsCyclePackingsAndMatchings_aux_evalOnes [AddCommGroup A] (g : Fin e → A) (S : Finset (Fin e)) :
    IP.evaluate g (ones S) = ∑ i ∈ S, g i := by
  simp [IP.evaluate, flowsCyclePackingsAndMatchings_aux_ones, ite_smul]

private theorem flowsCyclePackingsAndMatchings_aux_degree (a : Fin e → Fin n) (S : Finset (Fin e)) (v) :
    contribution a (ones S) v = (S.filter fun i ↦ a i = v).card := by
  simp [contribution, flowsCyclePackingsAndMatchings_aux_ones, ← sum_filter]
  congr 1
  ext
  simp [and_comm]

private theorem flowsCyclePackingsAndMatchings_aux_degreeOne (a : Fin e → Fin n) (S : Finset (Fin e)) (v) :
    contribution a (ones S) v = 1 ↔ ∃! i, i ∈ S ∧ a i = v := by
  rw [flowsCyclePackingsAndMatchings_aux_degree]
  norm_cast
  simp [card_eq_one_iff_existsUnique]

private theorem flowsCyclePackingsAndMatchings_aux_degreeLe (a : Fin e → Fin n) (S : Finset (Fin e)) :
    Binary (contribution a (ones S)) ↔ Set.InjOn a (S : Set (Fin e)) := by
  simp only [flowsCyclePackingsAndMatchings_aux_binary, flowsCyclePackingsAndMatchings_aux_degree,
    Int.natCast_nonneg, true_and]
  norm_cast
  simp only [card_le_one]
  constructor
  · intro h i hi j hj he
    exact h _ i (mem_filter.mpr ⟨hi, he⟩) j (mem_filter.mpr ⟨hj, rfl⟩)
  · intro h v i hi j hj
    exact h (mem_filter.mp hi).1 (mem_filter.mp hj).1
      ((mem_filter.mp hi).2.trans (mem_filter.mp hj).2.symm)

omit [AddCommGroup G] in
private theorem flowsCyclePackingsAndMatchings_aux_net (D : NetworkOpt.Digraph G n e) (S : Finset (Fin e)) :
    D.outflow (ones S) = ∑ i ∈ S, unitArc D i := by
  ext v
  simp only [ArcEndpoints.outflow, Pi.sub_apply, contribution, Finset.sum_apply,
    unitArc, unitNet, sum_sub_distrib]
  have h (a : Fin e → Fin n) :
      (∑ i, if a i = v then ones S i else 0) =
      ∑ i ∈ S, if a i = v then (1 : ℤ) else 0 := by
    rw [← filter_mem_eq_inter (s := univ) (t := S) |>.trans (univ_inter _), sum_filter]
    exact sum_congr rfl fun i _ ↦ by by_cases hi : i ∈ S <;> simp [flowsCyclePackingsAndMatchings_aux_ones,
      hi]
  rw [h, h]

/-- A unit circulation has a cycle decomposition. The outdegree bound makes
its cycles vertex-disjoint, even when distinct arcs have the same endpoints. -/
private theorem flowsCyclePackingsAndMatchings_aux_packIff (P : Packing G n e) (S : Finset (Fin e)) :
    P.Feasible S ↔ P.D.outflow (ones S) = 0 ∧
      Binary (contribution P.D.tail (ones S)) ∧ ∑ i ∈ S, P.D.gain i = P.target := by
  rw [flowsCyclePackingsAndMatchings_aux_net, flowsCyclePackingsAndMatchings_aux_degreeLe]
  constructor
  · rintro ⟨Z, rfl, h⟩
    exact ⟨Decoding.Packed.balance Z, Decoding.Packed.tails Z, (Decoding.Packed.labels Z).trans h⟩
  rintro ⟨h, hv, hg⟩
  obtain ⟨Z⟩ := Cycles.of_balance h
  have ha : Pairwise fun i j ↦ Disjoint (Z.cycle i).verts (Z.cycle j).verts := by
    intro i j hij
    apply disjoint_left.mpr
    intro v hv' hw
    simp only [SimpleCycle.verts, List.mem_toFinset, List.mem_map] at hv' hw
    obtain ⟨a, ha, rfl⟩ := hv'
    obtain ⟨b, hb, he⟩ := hw
    obtain rfl : b = a := hv (Z.mem hb) (Z.mem ha) he
    exact disjoint_left.mp (Z.apart hij) (List.mem_toFinset.mpr ha) (List.mem_toFinset.mpr hb)
  let Q : CyclePacking P.D := ⟨(List.finRange Z.count).map Z.cycle, by
    rw [List.pairwise_map]
    exact (List.nodup_finRange _).pairwise_of_forall_ne (fun _ _ _ _ h ↦ ha h)⟩
  have he : Packed.selected Q = S := by
    ext i
    simpa [Packed.selected, Q, Toll.uses] using (Z.arc_iff (a := i) (J := univ)).symm
  exact ⟨Q, he, (Decoding.Packed.labels Q).symm.trans (by rw [← he] at hg; exact hg)⟩

/-- Original arcs run from the outgoing copy to the incoming copy.
The final block contains the unit-capacity arcs between the copies. -/
private def flowsCyclePackingsAndMatchings_aux_pack (P : Packing G n e) : Flow G (n+n) (e+n) where
  D := ⟨⟨Fin.append (fun i ↦ (P.D.tail i).castAdd n) (Fin.natAdd n),
    Fin.append (fun i ↦ (P.D.head i).natAdd n) (Fin.castAdd n)⟩, Fin.append P.D.gain 0⟩
  lo := 0
  hi := 1
  balance := 0
  price := padCost P.price n
  target := P.target

local notation "splitGraph" => flowsCyclePackingsAndMatchings_aux_pack

private theorem flowsCyclePackingsAndMatchings_aux_packLoopless (P : Packing G n e) : (splitGraph P).D.Loopless := by
  simp only [ArcEndpoints.Loopless, flowsCyclePackingsAndMatchings_aux_pack, Fin.forall_fin_add,
    Fin.append_left, Fin.append_right]
  exact ⟨fun _ ↦ flowsCyclePackingsAndMatchings_aux_different _ _,
    fun _ ↦ flowsCyclePackingsAndMatchings_aux_different' _ _⟩

private theorem flowsCyclePackingsAndMatchings_aux_packBalance (P : Packing G n e) (x : Fin (e+n) → ℤ) :
    (splitGraph P).D.outflow x = (splitGraph P).balance ↔
      P.D.outflow (takeL x) = 0 ∧ takeR x = contribution P.D.tail (takeL x) := by
  have h : (splitGraph P).D.outflow x = (splitGraph P).balance ↔
      contribution P.D.tail (takeL x) = takeR x ∧ takeR x = contribution P.D.head (takeL x) := by
    simp only [flowsCyclePackingsAndMatchings_aux_pack, funext_iff, Fin.forall_fin_add,
      ArcEndpoints.outflow,
      Pi.sub_apply, flowsCyclePackingsAndMatchings_aux_split]
    have hl (i j : Fin n) : i.addNat n ≠ j.castAdd n := by
      intro he
      have := congrArg Fin.val he
      simp at this
      omega
    have hr (i j : Fin n) : j.castAdd n ≠ i.addNat n := (hl _ _).symm
    simp [contribution, flowsCyclePackingsAndMatchings_aux_left,
      flowsCyclePackingsAndMatchings_aux_right, sub_eq_zero, hl, hr]
  rw [h, ArcEndpoints.outflow, sub_eq_zero]
  exact ⟨fun w ↦ ⟨w.1.trans w.2, w.1.symm⟩, fun w ↦ ⟨w.2.symm, w.2.trans w.1⟩⟩

private theorem flowsCyclePackingsAndMatchings_aux_packFeas (P : Packing G n e) (x : Fin (e+n) → ℤ) :
    BoundedFlow (splitGraph P) x ↔
      P.D.outflow (takeL x) = 0 ∧ takeR x = contribution P.D.tail (takeL x) ∧
      Binary (takeL x) ∧ Binary (takeR x) ∧ IP.evaluate P.D.gain (takeL x) = P.target := by
  rw [BoundedFlow, flowsCyclePackingsAndMatchings_aux_packBalance]
  have he : IP.evaluate (splitGraph P).D.gain x = IP.evaluate P.D.gain (takeL x) :=
    flowsCyclePackingsAndMatchings_aux_eval _ _
  rw [he]
  simp only [flowsCyclePackingsAndMatchings_aux_pack, Fin.forall_fin_add,
    flowsCyclePackingsAndMatchings_aux_binary, flowsCyclePackingsAndMatchings_aux_left,
    flowsCyclePackingsAndMatchings_aux_right, and_assoc, Pi.zero_apply, Pi.one_apply]

/-- Edge indices are unchanged when orienting the two vertex classes. -/
private def flowsCyclePackingsAndMatchings_aux_match (P : Bipartite G l r e) : Flow G (l+r) e where
  D := ⟨⟨fun i ↦ (P.first i).castAdd r, fun i ↦ (P.second i).natAdd l⟩, P.gain⟩
  lo := 0
  hi := 1
  balance := Fin.append 1 (-1)
  price := P.price
  target := P.target

local notation "orient" => flowsCyclePackingsAndMatchings_aux_match

private theorem flowsCyclePackingsAndMatchings_aux_matchFeas (P : Bipartite G l r e) (S : Finset (Fin e)) :
    BoundedFlow (orient P) (ones S) ↔ P.Feasible S := by
  have hb : (orient P).D.outflow (ones S) = (orient P).balance ↔ P.Perfect S := by
    simp only [flowsCyclePackingsAndMatchings_aux_match, funext_iff, Fin.forall_fin_add,
      ArcEndpoints.outflow, Pi.sub_apply,
      Fin.append_left, Fin.append_right]
    have hd (a : Fin e → Fin l) (v : Fin l) := flowsCyclePackingsAndMatchings_aux_degreeOne a S v
    unfold contribution at hd
    have he (a : Fin e → Fin r) (v : Fin r) := flowsCyclePackingsAndMatchings_aux_degreeOne a S v
    unfold contribution at he
    simp [contribution, Bipartite.Perfect, hd, he]
  rw [BoundedFlow, hb]
  change _ ∧ Binary (ones S) ∧ IP.evaluate P.gain (ones S) = P.target ↔ _
  rw [flowsCyclePackingsAndMatchings_aux_evalOnes]
  exact and_congr_right fun _ ↦ and_iff_right (flowsCyclePackingsAndMatchings_aux_bin S)

/-- The empty list of tables has a vacuous splitting promise. -/
private def flowsCyclePackingsAndMatchings_aux_plain {H : Type} (Q : Flow H n e) : TableGraph H n e 0 where
  toPricedGraph := Q.toPricedGraph
  lo := Q.lo
  hi := Q.hi
  terminals := Fin.elim0
  table := Fin.elim0
  prices j := j.elim0
  displayed j := j.elim0
  target := Q.target

local notation "plain" => flowsCyclePackingsAndMatchings_aux_plain

private theorem flowsCyclePackingsAndMatchings_aux_labelled (Q : Flow G n e) (X : TableAssignment G e 0) :
    Labelled (plain Q) (.inl Q.balance) 0 X ↔ BoundedFlow Q X.x := by
  simp [Labelled, Ordinary, Linked, FlowBalance, TableGraph.Choices, totalLabel, BoundedFlow,
    flowsCyclePackingsAndMatchings_aux_plain, Pi.le_def, forall_and, and_assoc]

omit [AddCommGroup G] in
private theorem flowsCyclePackingsAndMatchings_aux_cost (Q : Flow G n e) (X : TableAssignment G e 0) :
    (plain Q).cost X = Q.cost X.x := by
  simp [TableGraph.cost, Flow.cost, flowsCyclePackingsAndMatchings_aux_plain]

private structure flowsCyclePackingsAndMatchings_aux_Group where
  carrier : Type
  add : AddCommGroup carrier
  finite : Fintype carrier

attribute [local instance] flowsCyclePackingsAndMatchings_aux_Group.add flowsCyclePackingsAndMatchings_aux_Group.finite
local notation "NetGroup" => flowsCyclePackingsAndMatchings_aux_Group

/-- Both maps preserve cost. The upward map needs to exist only for the
optimality comparison, while the downward map is applied to the actual reply. -/
private structure flowsCyclePackingsAndMatchings_aux_Reduction (H : NetGroup) where
  size : ℕ
  edges : ℕ
  w : IP.Fractions edges
  src : Value
  g : Fin (Fintype.card H.carrier) ≃ H.carrier
  n : ℕ
  e : ℕ
  Q : Flow H.carrier n e
  small : n + e ≤ 3 * size
  loopless : Q.D.Loopless
  X : Type
  enc : X → Value
  ok : X → Prop
  price : X → ℚ
  read : (Fin e → ℤ) → X
  down : ∀ x, BoundedFlow Q x → ok (read x) ∧ Q.cost x = price (read x)
  up : ∀ y, ok y → ∃ x, BoundedFlow Q x ∧ Q.cost x = price y
  empty : X
  unique : edges = 0 → ∀ x, x = empty
  emptyCode : edges = 0 → enc empty = .vec 0 Fin.elim0

local notation "NetReduction" => flowsCyclePackingsAndMatchings_aux_Reduction

variable {H : NetGroup}

private def flowsCyclePackingsAndMatchings_aux_input (R : NetReduction H) :=
  Value.pair ((plain R.Q).input R.g) (.integerVector R.Q.balance)

private def flowsCyclePackingsAndMatchings_aux_reply (b : Bool) (x z : Value) :=
  Value.pair (.bit b) (if b then .pair x z else .bit false)

private def flowsCyclePackingsAndMatchings_aux_out (R : NetReduction H) (b : Bool) (x : Fin R.e → ℤ) :=
  if R.edges = 0 then
    flowsCyclePackingsAndMatchings_aux_reply (decide (R.ok R.empty)) (.vec 0 Fin.elim0) (.bit false)
  else flowsCyclePackingsAndMatchings_aux_reply b (R.enc (R.read x)) (.bit false)

private def flowsCyclePackingsAndMatchings_aux_accept (R : NetReduction H) (out : Value) :=
  (out = noResult ∧ ∀ x, ¬R.ok x) ∨
    ∃ x aux, out = withResult (.pair (R.enc x) aux) ∧ R.ok x ∧
      ∀ y, R.ok y → R.price x ≤ R.price y

private theorem flowsCyclePackingsAndMatchings_aux_transfer (R : NetReduction H) (out : Value)
    (ho : FlowOptimum R.g (plain R.Q) R.Q.balance out) :
    ∃ (b : Bool) (x : Fin R.e → ℤ) (z : Value),
      out = flowsCyclePackingsAndMatchings_aux_reply b (.integerVector x) z ∧
      flowsCyclePackingsAndMatchings_aux_accept R (flowsCyclePackingsAndMatchings_aux_out R b x) := by
  have up (y) (hy : R.ok y) :
      ∃ A, Labelled (plain R.Q) (.inl R.Q.balance) 0 A ∧ (plain R.Q).cost A = R.price y := by
    obtain ⟨x, hx, hp⟩ := R.up y hy
    exact ⟨⟨x, Fin.elim0, Fin.elim0, Fin.elim0⟩, (flowsCyclePackingsAndMatchings_aux_labelled _ _).mpr hx,
      (flowsCyclePackingsAndMatchings_aux_cost _ _).trans hp⟩
  have empty (he : R.edges = 0) (b x) :
      flowsCyclePackingsAndMatchings_aux_accept R (flowsCyclePackingsAndMatchings_aux_out R b x) := by
    rw [flowsCyclePackingsAndMatchings_aux_out, ite_eq_left he]
    by_cases h : R.ok R.empty
    · rw [decide_eq_true h, ← R.emptyCode he]
      exact .inr ⟨R.empty, _, rfl, h, fun y _ ↦ (congrArg R.price (R.unique he y).symm).le⟩
    rw [decide_eq_false h]
    exact .inl ⟨rfl, fun y hy ↦ h (R.unique he y ▸ hy)⟩
  rcases ho with ⟨rfl, h⟩ | ⟨A, rfl, ha, hmin⟩
  · refine ⟨false, 0, .bit false, rfl, ?_⟩
    by_cases he : R.edges = 0
    · exact empty he _ _
    rw [flowsCyclePackingsAndMatchings_aux_out, ite_eq_right he]
    refine .inl ⟨rfl, fun y hy ↦ ?_⟩
    obtain ⟨B, hb, _⟩ := up y hy
    exact h B hb
  · refine ⟨true, A.x, _, rfl, ?_⟩
    by_cases he : R.edges = 0
    · exact empty he _ _
    rw [flowsCyclePackingsAndMatchings_aux_out, ite_eq_right he]
    obtain ⟨hx, hp⟩ := R.down A.x ((flowsCyclePackingsAndMatchings_aux_labelled _ _).mp ha)
    refine .inr ⟨R.read A.x, _, rfl, hx, fun y hy ↦ ?_⟩
    obtain ⟨B, hb, hc⟩ := up y hy
    rw [← hp, ← flowsCyclePackingsAndMatchings_aux_cost R.Q A, ← hc]
    exact hmin B hb

private def flowsCyclePackingsAndMatchings_aux_flowData (g : Fin (Fintype.card H.carrier) ≃ H.carrier)
    (P : Flow H.carrier n e) : NetReduction H where
  size := n+e
  edges := e
  w := P.price
  src := .boundedFlow g P
  g := g
  n := n+e
  e := e+e
  Q := subdivide P
  small := by omega
  loopless := flowsCyclePackingsAndMatchings_aux_loopless P
  X := Fin e → ℤ
  enc := Value.integerVector
  ok := BoundedFlow P
  price := P.cost
  read := takeL
  down := by
    intro x hx
    refine ⟨((flowsCyclePackingsAndMatchings_aux_subFeas P _).mp hx).1, ?_⟩
    simp [Flow.cost, flowsCyclePackingsAndMatchings_aux_subdivide]
  up := by
    intro y hy
    refine ⟨Fin.append y y, ?_, ?_⟩
    · simpa only [flowsCyclePackingsAndMatchings_aux_subFeas,
        flowsCyclePackingsAndMatchings_aux_left_append, flowsCyclePackingsAndMatchings_aux_right_append,
        and_true] using hy
    simp [Flow.cost, flowsCyclePackingsAndMatchings_aux_subdivide]
  empty := 0
  unique := by rintro rfl x; exact funext fun i ↦ i.elim0
  emptyCode := by rintro rfl; exact congrArg (Value.vec 0) (funext fun i ↦ i.elim0)

private def flowsCyclePackingsAndMatchings_aux_packData (g : Fin (Fintype.card H.carrier) ≃ H.carrier)
    (P : Packing H.carrier n e) : NetReduction H where
  size := n+e
  edges := e
  w := P.price
  src := .packInput g P
  g := g
  n := n+n
  e := e+n
  Q := splitGraph P
  small := by omega
  loopless := flowsCyclePackingsAndMatchings_aux_packLoopless P
  X := Finset (Fin e)
  enc := Value.mask
  ok := P.Feasible
  price := P.cost
  read x := chosen (takeL x)
  down := by
    intro x hx
    obtain ⟨hb, he, hu, hv, hg⟩ := (flowsCyclePackingsAndMatchings_aux_packFeas P _).mp hx
    rw [flowsCyclePackingsAndMatchings_aux_packIff, ← flowsCyclePackingsAndMatchings_aux_evalOnes,
      Packing.cost, ← flowsCyclePackingsAndMatchings_aux_evalOnes,
      flowsCyclePackingsAndMatchings_aux_recover hu]
    refine ⟨⟨hb, he ▸ hv, hg⟩, ?_⟩
    simp [Flow.cost, flowsCyclePackingsAndMatchings_aux_pack]
  up := by
    intro S hs
    obtain ⟨hb, hv, hg⟩ := (flowsCyclePackingsAndMatchings_aux_packIff P S).mp hs
    refine ⟨Fin.append (ones S) (contribution P.D.tail (ones S)), ?_, ?_⟩
    · rw [flowsCyclePackingsAndMatchings_aux_packFeas, flowsCyclePackingsAndMatchings_aux_left_append,
        flowsCyclePackingsAndMatchings_aux_right_append, flowsCyclePackingsAndMatchings_aux_evalOnes]
      exact ⟨hb, rfl, flowsCyclePackingsAndMatchings_aux_bin S, hv, hg⟩
    simp [Flow.cost, flowsCyclePackingsAndMatchings_aux_pack, flowsCyclePackingsAndMatchings_aux_evalOnes,
      Packing.cost]
  empty := ∅
  unique := by rintro rfl x; ext i; exact i.elim0
  emptyCode := by rintro rfl; exact congrArg (Value.vec 0) (funext fun i ↦ i.elim0)

private def flowsCyclePackingsAndMatchings_aux_matchData (g : Fin (Fintype.card H.carrier) ≃ H.carrier)
    (P : Bipartite H.carrier l r e) : NetReduction H where
  size := l+r+e
  edges := e
  w := P.price
  src := .perfectInput g P
  g := g
  n := l+r
  e := e
  Q := orient P
  small := by omega
  loopless := fun _ ↦ flowsCyclePackingsAndMatchings_aux_different _ _
  X := Finset (Fin e)
  enc := Value.mask
  ok := P.Feasible
  price := P.cost
  read := chosen
  down := by
    intro x hx
    have hu : Binary x := hx.2.1
    rw [← flowsCyclePackingsAndMatchings_aux_matchFeas, Bipartite.cost,
      ← flowsCyclePackingsAndMatchings_aux_evalOnes, flowsCyclePackingsAndMatchings_aux_recover hu]
    exact ⟨hx, rfl⟩
  up := fun y hy ↦
    ⟨ones y, (flowsCyclePackingsAndMatchings_aux_matchFeas _ _).mpr hy,
      flowsCyclePackingsAndMatchings_aux_evalOnes _ _⟩
  empty := ∅
  unique := by rintro rfl x; ext i; exact i.elim0
  emptyCode := by rintro rfl; exact congrArg (Value.vec 0) (funext fun i ↦ i.elim0)

/-! The programs for the three graph transformations share the interpretation
of bounds, labels and costs and the same subroutine for the empty table list. -/

section Arrays

variable {Ω : Type*} {E : Env Ω} {N M L K : Ω → ℕ}
  {B : Ω → Type} [∀ u, AddCommGroup (B u)] {g : ∀ u, Fin (M u) ≃ B u}

private theorem flowsCyclePackingsAndMatchings_aux_tableProgram {P : ∀ u, Flow (B u) (N u) (L u)}
    (h : SP E (fun u ↦ .boundedFlow (g u) (P u))) :
    SP E (fun u ↦ .pair ((plain (P u)).input (g u)) (.integerVector (P u).balance)) := by
  have a := h.snd.snd.fst
  have labels := a.snd.snd.fst.both (a.snd.snd.snd.both h.snd.snd.snd)
  have arcs : SP E (fun u ↦ .vec (L u) fun i ↦
      .endpoints ((P u).D.tail i, (P u).D.head i)) := by
    refine a.fst.fst.len.vec fun _ l hi ↦ ?_
    exact ((a.fst.fst.pull l).get (i := fun i ↦ i.2) hi).both
      ((a.fst.snd.pull l).get (i := fun i ↦ i.2) hi)
  have tab : SP E (fun u ↦ .vec 0 ((plain (P u)).tableInput (g u))) :=
    (Run.zero E).vec fun D _ _ ↦ (Run.arg D).congr fun i ↦ i.2.elim0
  exact (h.fst.len.both (labels.both ((arcs.both (h.snd.fst.both a.snd.fst)).both tab))).both h.fst

private theorem flowsCyclePackingsAndMatchings_aux_append {a : ∀ u, Fin (L u) → Fin (N u)}
    {b : ∀ u, Fin (K u) → Fin (N u)}
    (ha : SP E (fun u ↦ .vec (L u) fun i ↦ .idx (a u i)))
    (hb : SP E (fun u ↦ .vec (K u) fun i ↦ .idx (b u i))) :
    SP E (fun u ↦ .vec (L u + K u) fun i ↦ .idx (Fin.append (a u) (b u) i).val) :=
  Run.concat (U := fun u ↦ Fin (N u)) (encode := fun _ v ↦ .idx v) (x := a) (y := b) ha hb

private theorem flowsCyclePackingsAndMatchings_aux_shift {a : ∀ u, Fin (L u) → Fin (K u)}
    (hn : SP E (fun u ↦ .idx (N u)))
    (ha : SP E (fun u ↦ .vec (L u) fun i ↦ .idx (a u i))) :
    SP E (fun u ↦ .vec (L u) fun i ↦ .idx (Fin.natAdd (N u) (a u i))) :=
  ha.len.vec fun _ l hi ↦ (hn.pull l).add ((ha.pull l).get (i := fun i ↦ i.2) hi)

private theorem flowsCyclePackingsAndMatchings_aux_indices (h : SP E (fun u ↦ .idx (N u))) :
    SP E (fun u ↦ .vec (N u) fun i ↦ .idx i.val) :=
  h.vec fun _ _ hi ↦ hi

private theorem flowsCyclePackingsAndMatchings_aux_padPrices {c : ∀ u, IP.Fractions (L u)}
    (h : SP E (fun u ↦ .fractions (c u))) (hk : SP E (fun u ↦ .idx (K u))) :
    SP E (fun u ↦ .fractions (padCost (c u) (K u))) := by
  have hn : SP E (fun u ↦ .vec (K u) fun _ ↦ .rat ((1 : ℕ) : ℚ)) :=
    hk.vec fun D _ _ ↦ (Run.oneQ D).congr fun _ ↦ by simp
  exact (appendProgram h.fst (zeroProgram hk)).both
    (Run.concat (U := fun _ ↦ ℕ) (encode := fun _ v ↦ .rat v)
      (x := fun u ↦ (c u).den) (y := fun _ ↦ 1) h.snd hn)

private theorem flowsCyclePackingsAndMatchings_aux_padLabels {a : ∀ u, Fin (L u) → B u} {z : ∀ u, B u}
    (ht : SP E (fun u ↦ .fixedTable (g u)))
    (ha : SP E (fun u ↦ .labels (g u) (a u)))
    (hz : SP E (fun u ↦ .groupIndex (g u) (z u)))
    (hk : SP E (fun u ↦ .idx (K u))) :
    SP E (fun u ↦ .labels (g u) (Fin.append (a u) (0 : Fin (K u) → B u))) := by
  let data := fun u ↦ GroupSFM.Labelling.mk (M u) (B u) inferInstance (g u) (a u) (z u)
  have hd : SP E (fun u ↦ (data u).input) := ht.both (ha.both hz)
  have hi : SP E (fun u ↦ .groupIndex (g u) 0) := (Run.labellingGroup (L := data) hd).fst
  exact Run.concat (U := B) (encode := fun u ↦ Value.groupIndex (g u))
    (x := a) (y := fun _ ↦ 0) ha (hk.vec fun _ l _ ↦ hi.pull l)

private theorem flowsCyclePackingsAndMatchings_aux_firstBlock {x : ∀ u, Fin (L u + K u) → ℤ}
    (he : SP E (fun u ↦ .idx (L u))) (hx : SP E (fun u ↦ .integerVector (x u))) :
    SP E (fun u ↦ .integerVector (flowsCyclePackingsAndMatchings_aux_left (n := L u) (m := K u) (x u))) := by
  refine he.vector fun _ l hi ↦ ?_
  exact (hx.pull l).entry (j := fun i : Steps L ↦ i.2.castAdd (K i.1)) hi

private theorem flowsCyclePackingsAndMatchings_aux_mask {x : ∀ u, Fin (L u) → ℤ}
    (h : SP E (fun u ↦ .integerVector (x u))) :
    SP E (fun u ↦ .mask (chosen (x u))) := by
  refine h.len.mask fun D l hi ↦ ?_
  exact (((h.pull l).entry (j := fun i ↦ i.2) hi).eqQ (Run.oneQ D)).iff fun _ ↦ by
    simp [flowsCyclePackingsAndMatchings_aux_chosen]

private theorem flowsCyclePackingsAndMatchings_aux_unit (h : SP E (fun u ↦ .idx (N u))) :
    SP E (fun u ↦ .integerVector (1 : Fin (N u) → ℤ)) := by
  refine h.vector fun D _ _ ↦ ?_
  simpa using Run.oneQ D

private theorem flowsCyclePackingsAndMatchings_aux_subProgram {P : ∀ u, Flow (B u) (N u) (L u)}
    (h : SP E (fun u ↦ .boundedFlow (g u) (P u))) :
    SP E (fun u ↦ .boundedFlow (g u) (subdivide (P u))) := by
  have a := h.snd.snd.fst
  have hl := h.snd.fst.fst
  have hu := h.snd.fst.snd
  have he := hl.len
  have hw := flowsCyclePackingsAndMatchings_aux_shift (a := fun _ j ↦ j) h.fst.len
    (flowsCyclePackingsAndMatchings_aux_indices he)
  have ht := flowsCyclePackingsAndMatchings_aux_append (a := fun u j ↦ ((P u).D.tail j).castAdd (L u)) a.fst.fst hw
  have hh := flowsCyclePackingsAndMatchings_aux_append (b := fun u j ↦ ((P u).D.head j).castAdd (L u)) hw a.fst.snd
  have hg := flowsCyclePackingsAndMatchings_aux_padLabels a.snd.snd.fst a.snd.snd.snd h.snd.snd.snd he
  have data := (ht.both hh).both
    ((flowsCyclePackingsAndMatchings_aux_padPrices a.snd.fst he).both (a.snd.snd.fst.both hg))
  exact (appendProgram h.fst (zeroProgram he)).both
    (((appendProgram hl hl).both (appendProgram hu hu)).both (data.both h.snd.snd.snd))

private theorem flowsCyclePackingsAndMatchings_aux_packProgram {P : ∀ u, Packing (B u) (N u) (L u)}
    (h : SP E (fun u ↦ .packInput (g u) (P u))) :
    SP E (fun u ↦ .boundedFlow (g u) (splitGraph (P u))) := by
  have hn := h.fst.fst
  have a := h.fst.snd
  have he := a.fst.fst.len.add hn
  have idv := flowsCyclePackingsAndMatchings_aux_indices hn
  have hw := flowsCyclePackingsAndMatchings_aux_shift (a := fun _ j ↦ j) hn idv
  have ht := flowsCyclePackingsAndMatchings_aux_append (a := fun u j ↦ ((P u).D.tail j).castAdd (N u)) a.fst.fst hw
  have hh := flowsCyclePackingsAndMatchings_aux_append (b := fun u ↦ Fin.castAdd (N u))
    (flowsCyclePackingsAndMatchings_aux_shift hn a.fst.snd) idv
  have hg := flowsCyclePackingsAndMatchings_aux_padLabels a.snd.snd.fst a.snd.snd.snd h.snd hn
  have data := (ht.both hh).both
    ((flowsCyclePackingsAndMatchings_aux_padPrices a.snd.fst hn).both (a.snd.snd.fst.both hg))
  exact (zeroProgram (hn.add hn)).both
    (((zeroProgram he).both (flowsCyclePackingsAndMatchings_aux_unit he)).both (data.both h.snd))

private theorem flowsCyclePackingsAndMatchings_aux_matchProgram {P : ∀ u, Bipartite (B u) (N u) (K u) (L u)}
    (h : SP E (fun u ↦ .perfectInput (g u) (P u))) :
    SP E (fun u ↦ .boundedFlow (g u) (orient (P u))) := by
  have a := h.snd.fst
  have he := a.fst.fst.len
  have data := (a.fst.fst.both (flowsCyclePackingsAndMatchings_aux_shift h.fst.fst a.fst.snd)).both a.snd
  exact (appendProgram (flowsCyclePackingsAndMatchings_aux_unit h.fst.fst)
    (negProgram (flowsCyclePackingsAndMatchings_aux_unit h.fst.snd))).both
    (((zeroProgram he).both (flowsCyclePackingsAndMatchings_aux_unit he)).both (data.both h.snd.snd))

end Arrays

local notation "netInput" => flowsCyclePackingsAndMatchings_aux_input
local notation "netReply" => flowsCyclePackingsAndMatchings_aux_reply
local notation "netOut" => flowsCyclePackingsAndMatchings_aux_out

/-- Operations needed before and after the call. The edge-free test can
be performed without a positive denominator or an initial rational unit. -/
private structure flowsCyclePackingsAndMatchings_aux_Programs (I : NetGroup → Type)
    (F : ∀ H, I H → NetReduction H) : Prop where
  words : ∀ H, Time (fun i ↦ (F H i).size) (fun i ↦ (F H i).src.words)
  arg : ∀ {Ω : Type 1} (H : Ω → NetGroup) (i : ∀ u, I (H u)) (E : Env Ω),
    E.src = (fun u ↦ (F (H u) (i u)).src) → Act E (fun u ↦ (F (H u) (i u)).src)
  fields : ∀ {Ω : Type 1} (H : Ω → NetGroup) (i : ∀ u, I (H u)) {E : Env Ω},
    Act E (fun u ↦ (F (H u) (i u)).src) →
    Act E (fun u ↦ .fractions (F (H u) (i u)).w) ∧
    Act E (fun u ↦ .fixedTable (F (H u) (i u)).g)
  test : ∀ {Ω : Type 1} (H : Ω → NetGroup) (i : ∀ u, I (H u)) {E : Env Ω},
    (∀ u, (F (H u) (i u)).edges = 0) →
    Seed.SP E (fun u ↦ (F (H u) (i u)).src) →
    Seed.SP E (fun u ↦ .bit (decide ((F (H u) (i u)).ok (F (H u) (i u)).empty)))
  prepare : ∀ {Ω : Type 1} (H : Ω → NetGroup) (i : ∀ u, I (H u)) {E : Env Ω},
    SP E (fun u ↦ (F (H u) (i u)).src) →
    SP E (fun u ↦ .boundedFlow (F (H u) (i u)).g (F (H u) (i u)).Q)
  restore : ∀ {Ω : Type 1} (H : Ω → NetGroup) (i : ∀ u, I (H u)) {E : Env Ω}
    (x : ∀ u, Fin (F (H u) (i u)).e → ℤ),
    SP E (fun u ↦ (F (H u) (i u)).src) →
    SP E (fun u ↦ .integerVector (x u)) →
    SP E (fun u ↦ (F (H u) (i u)).enc ((F (H u) (i u)).read (x u)))

local notation "NetPrograms" => flowsCyclePackingsAndMatchings_aux_Programs

variable {I : NetGroup → Type} {F : ∀ H, I H → NetReduction H}

/-- Indexing by the executed subroutine call gives one program for all group
presentations. Its time and bit allowances include the respective call costs. -/
private structure flowsCyclePackingsAndMatchings_aux_Trace {I : NetGroup → Type} (F : ∀ H, I H → NetReduction H)
    (p : ICode) where
  H : NetGroup
  i : I H
  t : Cost
  b : Bool
  x : Fin (F H i).e → ℤ
  z : Value
  run : IExec p (netInput (F H i)) t (netReply b (.integerVector x) z)

local notation "NetTrace" => flowsCyclePackingsAndMatchings_aux_Trace

private def flowsCyclePackingsAndMatchings_aux_env (F : ∀ H, I H → NetReduction H) (p : ICode) :
    Env (NetTrace F p) where
  oracle _ := silent
  N u := (F u.H u.i).src.words + u.t.time
  src u := (F u.H u.i).src
  pre u B := (F u.H u.i).src.width + u.t.bits ≤ B
  words := Small.base.mono fun _ ↦ Nat.le_add_right ..
  width := Small.budget fun _ _ h ↦ (Nat.le_add_right ..).trans h

private theorem flowsCyclePackingsAndMatchings_aux_emptyProgram (pr : NetPrograms I F)
    {Ω : Type 1} (A : Ω → NetGroup) (i : ∀ u, I (A u)) (E : Env Ω)
    (hs : ∀ u, E.oracle u = silent)
    (he : E.src = fun u ↦ (F (A u) (i u)).src)
    (hz : ∀ u, (F (A u) (i u)).edges = 0) :
    Act E (fun u ↦ netReply (decide ((F (A u) (i u)).ok (F (A u) (i u)).empty))
      (.vec 0 Fin.elim0) (.bit false)) := by
  have h := pr.arg A i E he
  obtain ⟨_, tab⟩ := (pr.fields A i h).2
  obtain ⟨_, same⟩ := h
  have pad := same.pair (tab.pair same)
  have init := pad.comp (Seed.Integral.start (fun u ↦ ((F (A u) (i u)).g.symm 0).pos) pad.out)
  have a : Seed.SP E (fun u ↦ (F (A u) (i u)).src) := he ▸ Seed.Run.arg E
  have test := pr.test A i hz a
  have v : Seed.SP E (fun _ ↦ .vec 0 Fin.elim0) :=
    (Seed.Run.zero E).vec fun D _ _ ↦ (Seed.Run.arg D).congr fun j ↦ j.2.elim0
  have ans := test.both (test.holds.ite (v.both (Seed.Run.no E)) (Seed.Run.no E))
  obtain ⟨_, run⟩ := Seed.Integral.discrete hs ans
  rw [← he] at same
  exact ⟨_, ((init.comp init.out.first).pair same).comp run⟩

private theorem flowsCyclePackingsAndMatchings_aux_restore (pr : NetPrograms I F)
    {Ω : Type 1} (A : Ω → NetGroup) (i : ∀ u, I (A u)) (E : Env Ω)
    (b : Ω → Bool) (x : ∀ u, Fin (F (A u) (i u)).e → ℤ) (z : Ω → Value)
    (a : SP E (fun u ↦ (F (A u) (i u)).src))
    (k : SP E (fun u ↦ netReply (b u) (.integerVector (x u)) (z u))) :
    SP E (fun u ↦ netReply (b u) ((F (A u) (i u)).enc ((F (A u) (i u)).read (x u)))
      (.bit false)) := by
  refine k.fst.both (k.fst.holds.branchOn (Q := fun _ _ ↦ True) ?_ ?_)
  · intro D t
    have y : SP D (fun u ↦ .pair (.integerVector (x u.val)) (z u.val)) :=
      (k.snd.pull t).congr fun u ↦ ite_eq_left u.property
    have w := pr.restore (fun u : {u // b u = true} ↦ A u.val) (fun u ↦ i u.val)
      (fun u ↦ x u.val) (a.pull t) y.fst
    exact (w.both (Run.no D)).congr fun u ↦ (ite_eq_left u.property).symm
  · intro D t
    exact (Run.no D).congr fun u ↦ (ite_eq_right u.property).symm

private theorem flowsCyclePackingsAndMatchings_aux_assemble (pr : NetPrograms I F) (p : ICode) :
    Act (flowsCyclePackingsAndMatchings_aux_env F p) (fun u ↦ netOut (F u.H u.i) u.b u.x) := by
  let E := flowsCyclePackingsAndMatchings_aux_env F p
  let C := fun u : NetTrace F p ↦ (F u.H u.i).edges = 0
  have h := pr.arg (fun u ↦ u.H) (fun u ↦ u.i) E rfl
  have hw := (pr.fields (fun u : NetTrace F p ↦ u.H) (fun u ↦ u.i) h).1
  apply hw.fst.len.byZero
  · have ans := flowsCyclePackingsAndMatchings_aux_emptyProgram pr (fun u : {u // C u} ↦ u.val.H) (fun u ↦ u.val.i)
      (E.on C) (fun _ ↦ rfl) rfl (fun u ↦ u.property)
    simpa only [flowsCyclePackingsAndMatchings_aux_out, show ∀ u : {u // C u},
      (F u.val.H u.val.i).edges = 0 from
      fun u ↦ u.property, ite_true] using ans
  let D := E.on fun u ↦ ¬ C u
  let A := fun u : {u // ¬ C u} ↦ u.val.H
  let i := fun u : {u // ¬ C u} ↦ u.val.i
  let R := fun u ↦ F (A u) (i u)
  have pos (u) : 0 < (R u).edges := Nat.pos_of_ne_zero u.property
  have arg := pr.arg A i D rfl
  have pre : Act D (fun u ↦ netInput (R u)) := by
    apply Act.begin (E := D) (fun _ ↦ rfl) arg (pr.fields A i arg).1 pos
    exact flowsCyclePackingsAndMatchings_aux_tableProgram (P := fun u ↦ (R u).Q) (g := fun u ↦ (R u).g)
      (pr.prepare A i (Run.arg D))
  have call : Seed.Integral.Runs D.N D.pre (fun u ↦ netInput (R u)) p
      (fun u ↦ netReply u.val.b (.integerVector u.val.x) u.val.z) :=
    ⟨fun u ↦ u.val.t, fun u ↦ u.val.run, Small.base.mono (fun _ ↦ Nat.le_add_left ..),
      Small.budget fun _ _ ht ↦ (Nat.le_add_left ..).trans ht⟩
  obtain ⟨_, prep⟩ := pre
  obtain ⟨_, same⟩ := arg
  have save := same.pair (prep.comp call)
  let src := fun u : {u // ¬ C u} ↦
    Value.pair (R u).src (netReply u.val.b (.integerVector u.val.x) u.val.z)
  let D' : Env {u // ¬ C u} := ⟨fun _ ↦ silent, D.N, src, D.pre, save.out.1, save.out.2⟩
  have post : Act D' (fun u ↦ netOut (R u) u.val.b u.val.x) := by
    have a : Act D' src := Act.arg _ rfl
    apply Act.begin (E := D') (fun _ ↦ rfl) a (pr.fields A i a.fst).1 pos
    have y : SP D' src := Run.arg D'
    exact (flowsCyclePackingsAndMatchings_aux_restore pr A i D' (fun u ↦ u.val.b) (fun u ↦ u.val.x)
      (fun u ↦ u.val.z) y.fst y.snd).congr fun u ↦ (ite_eq_right u.property).symm
  obtain ⟨_, restore⟩ := post
  exact ⟨_, save.comp restore⟩

private theorem flowsCyclePackingsAndMatchings_aux_width (pr : NetPrograms I F) (H : NetGroup) :
    Small (fun i ↦ (F H i).size) (fun i B ↦ (F H i).src.width ≤ B)
      (fun i ↦ (netInput (F H i)).width) := by
  let π : ULift.{1} (I H) → I H := ULift.down
  let R := fun u ↦ F H (π u)
  let D := make (fun u ↦ (R u).size) (fun u ↦ (R u).src) ((pr.words H).pull π)
  have h := flowsCyclePackingsAndMatchings_aux_tableProgram (P := fun u ↦ (R u).Q) (g := fun u ↦ (R u).g)
    (pr.prepare (fun _ ↦ H) π (E := D) (Run.arg D))
  exact (h.integer (fun _ ↦ rfl)).width.pull (fun i : I H ↦ ULift.up i)

/-- Charge the single call to Theorem 9.1 at the dimensions of the reduced
network. Only after fixing the group do we absorb the coefficient into the
degrees for the two bounds. -/
private theorem flowsCyclePackingsAndMatchings_aux_solve (pr : NetPrograms I F) :
    ∃ q : ICode, ∀ H, ∃ c d : ℕ, ∀ i : I H, let R := F H i
      SolvesNetwork R.enc R.ok R.price q c d R.size R.src := by
  obtain ⟨p, time, bits, _, _, hp⟩ := optimizationOverFlows
  obtain ⟨q, t, he, ht, hw⟩ := flowsCyclePackingsAndMatchings_aux_assemble pr p
  refine ⟨q, fun H ↦ ?_⟩
  obtain ⟨C, hp⟩ := hp H.carrier
  let R := F H
  let N := fun i ↦ (R i).size
  let P := fun i B ↦ (R i).src.width ≤ B
  let dim := fun i ↦ (plain (R i).Q).dimensions
  have hd : Time N dim := ((Small.const 3).mul Small.base).mono fun i ↦ by
    simpa [dim, TableGraph.dimensions] using (R i).small
  have call (i : I H) : ∃ a : NetTrace F p,
      (F a.H a.i).src = (R i).src ∧
      a.t.time ≤ C * (dim i + 2) ^ time (Fintype.card H.carrier) ∧
      a.t.bits ≤ C * (dim i + (netInput (R i)).width + 2) ^ bits (Fintype.card H.carrier) ∧
      flowsCyclePackingsAndMatchings_aux_accept (R i) (netOut (F a.H a.i) a.b a.x) := by
    obtain ⟨s, out, run, _, st, sb, ho⟩ :=
      hp (R i).g (plain (R i).Q) (R i).Q.balance ⟨(R i).loopless, fun j ↦ j.elim0⟩
    obtain ⟨b, x, z, hout, hacc⟩ := flowsCyclePackingsAndMatchings_aux_transfer (R i) out ho
    rw [hout] at run
    exact ⟨⟨H, i, s, b, x, z, run⟩, rfl, st, sb, hacc⟩
  choose a hsrc htime hbits ha using call
  have ta : Time N (fun i ↦ (a i).t.time) :=
    ((Small.const C).mul ((hd.add (.const 2)).pow _)).mono htime
  have inputWidth := flowsCyclePackingsAndMatchings_aux_width pr H
  have wa : Small N P (fun i ↦ (a i).t.bits) :=
    ((Small.const C).mul (((hd.of_time.add inputWidth).add (.const 2)).pow _)).mono hbits
  have tw : Time N (fun i ↦ (flowsCyclePackingsAndMatchings_aux_env F p).N (a i)) :=
    ((pr.words H).add ta).mono fun i ↦ by simp [flowsCyclePackingsAndMatchings_aux_env, hsrc, R]
  have wb : Small N P (fun i ↦ (F (a i).H (a i).i).src.width + (a i).t.bits) :=
    (Small.budget (fun i B h ↦ by rw [hsrc]; exact h)).add wa
  obtain ⟨c, hc⟩ := ht.bound
  obtain ⟨d, hb⟩ := hw
  have tout : Time N (fun i ↦ (t (a i)).time) :=
    ((tw.add (.const 2)).pow c).mono fun i ↦ hc (a i)
  have bout : Small N P (fun i ↦ (t (a i)).bits) :=
    (((tw.of_time.add wb).add (.const 2)).pow d).mono fun i ↦ hb (a i) _ le_rfl
  obtain ⟨c, hc⟩ := tout.bound
  obtain ⟨d, hb⟩ := bout
  refine ⟨c, d, fun i ↦ ?_⟩
  have run := he (a i)
  change IExec q (F (a i).H (a i).i).src _ _ at run
  rw [hsrc] at run
  exact ⟨_, _, run, (Seed.Integral.noCalls run).1, by rw [one_mul]; exact hc i,
    by rw [one_mul]; exact hb i _ le_rfl, ha i⟩

section InputSize

variable {Ω : Type} {N L K M : Ω → ℕ}

private abbrev flowsCyclePackingsAndMatchings_aux_words (N : Ω → ℕ) (x : Ω → Value) :=
  Time N (fun u ↦ (x u).words)

local notation "NetWords" => flowsCyclePackingsAndMatchings_aux_words

private theorem flowsCyclePackingsAndMatchings_aux_ratWords {x : ∀ u, Fin (L u) → ℚ} (hl : Time N L) :
    NetWords N (fun u ↦ .rats (x u)) :=
  WordCost.vec hl (.const 1)

private theorem flowsCyclePackingsAndMatchings_aux_finWords {x : ∀ u, Fin (L u) → Fin (K u)} (hl : Time N L)
    (hk : Time N K) : NetWords N (fun u ↦ .vec (L u) fun i ↦ .idx (x u i)) :=
  WordCost.vec hl ((hk.pull Sigma.fst).mono fun j ↦ (x j.1 j.2).isLt)

local notation "pairBound" => WordCost.pair
local notation "ratBound" => flowsCyclePackingsAndMatchings_aux_ratWords

private theorem flowsCyclePackingsAndMatchings_aux_edgeWords
    {g : Ω → (Fin (Fintype.card H.carrier) ≃ H.carrier)}
    {a : ∀ u, Fin (L u) → Fin (K u)} {b : ∀ u, Fin (L u) → Fin (M u)}
    {w : ∀ u, IP.Fractions (L u)} {z : ∀ u, Fin (L u) → H.carrier}
    (hl : Time N L) (hk : Time N K) (hm : Time N M) :
    NetWords N (fun u ↦ .edgeData (g u) (a u) (b u) (w u) (z u)) := by
  let m := Fintype.card H.carrier
  have ht : NetWords N (fun u ↦ .fixedTable (g u)) :=
    WordCost.vec (.const m)
      (flowsCyclePackingsAndMatchings_aux_finWords (.const m) (.const m))
  exact pairBound (pairBound (flowsCyclePackingsAndMatchings_aux_finWords hl hk)
      (flowsCyclePackingsAndMatchings_aux_finWords hl hm))
    (pairBound (pairBound (ratBound hl) (ratBound hl))
      (pairBound ht (flowsCyclePackingsAndMatchings_aux_finWords hl (.const m))))

private theorem flowsCyclePackingsAndMatchings_aux_targetWords {g : Ω → (Fin (Fintype.card H.carrier) ≃ H.carrier)}
    {z : Ω → H.carrier} : NetWords N (fun u ↦ .groupIndex (g u) (z u)) :=
  (Small.const (Fintype.card H.carrier)).mono fun u ↦ ((g u).symm (z u)).isLt

private theorem flowsCyclePackingsAndMatchings_aux_flowWords {g : Ω → (Fin (Fintype.card H.carrier) ≃ H.carrier)}
    {P : ∀ u, Flow H.carrier (K u) (L u)} :
    NetWords (fun u ↦ K u + L u) (fun u ↦ .boundedFlow (g u) (P u)) := by
  have hk : Time (fun u ↦ K u + L u) K := Small.base.mono fun _ ↦ Nat.le_add_right ..
  have hl : Time (fun u ↦ K u + L u) L := Small.base.mono fun _ ↦ Nat.le_add_left ..
  exact pairBound (ratBound hk) (pairBound (pairBound (ratBound hl) (ratBound hl))
    (pairBound (flowsCyclePackingsAndMatchings_aux_edgeWords (H := H) hl hk hk)
      (flowsCyclePackingsAndMatchings_aux_targetWords (H := H))))

private theorem flowsCyclePackingsAndMatchings_aux_packWords {g : Ω → (Fin (Fintype.card H.carrier) ≃ H.carrier)}
    {P : ∀ u, Packing H.carrier (K u) (L u)} :
    NetWords (fun u ↦ K u + L u) (fun u ↦ .packInput (g u) (P u)) := by
  have hk : Time (fun u ↦ K u + L u) K := Small.base.mono fun _ ↦ Nat.le_add_right ..
  have hl : Time (fun u ↦ K u + L u) L := Small.base.mono fun _ ↦ Nat.le_add_left ..
  exact pairBound (pairBound (hk.add (.const 1)) (flowsCyclePackingsAndMatchings_aux_edgeWords (H := H) hl hk hk))
    (flowsCyclePackingsAndMatchings_aux_targetWords (H := H))

private theorem flowsCyclePackingsAndMatchings_aux_matchWords {g : Ω → (Fin (Fintype.card H.carrier) ≃ H.carrier)}
    {P : ∀ u, Bipartite H.carrier (K u) (M u) (L u)} :
    NetWords (fun u ↦ K u + M u + L u) (fun u ↦ .perfectInput (g u) (P u)) := by
  let size := fun u ↦ K u + M u + L u
  have hk : Time size K := Small.base.mono fun u ↦ by unfold size; omega
  have hm : Time size M := Small.base.mono fun u ↦ by unfold size; omega
  have hl : Time size L := Small.base.mono fun _ ↦ Nat.le_add_left ..
  exact pairBound (pairBound (hk.add (.const 1)) (hm.add (.const 1)))
    (pairBound (flowsCyclePackingsAndMatchings_aux_edgeWords (H := H) hl hk hm)
      (flowsCyclePackingsAndMatchings_aux_targetWords (H := H)))

end InputSize

section Edgeless

variable {Ω : Type 1} {E : Env Ω} {B : Ω → Type} [∀ u, AddCommGroup (B u)]
  {M N L K : Ω → ℕ} {g : ∀ u, Fin (M u) ≃ B u}

/-- With no cost registers the identity test is still available. Only the
identity is equal to its own double in the addition table. -/
private theorem flowsCyclePackingsAndMatchings_aux_identity {z : ∀ u, B u}
    (ht : Seed.SP E (fun u ↦ .fixedTable (g u)))
    (ha : Seed.SP E (fun u ↦ .groupIndex (g u) (z u))) :
    Seed.SP E (fun u ↦ .bit (decide (0 = z u))) := by
  let j := fun u ↦ (g u).symm (z u)
  have h := ((ht.get (i := j) ha).get (i := j) ha).eqFin ha
  exact h.iff fun u ↦ by simp [j, eq_comm]

private theorem flowsCyclePackingsAndMatchings_aux_flowTest {P : ∀ u, Flow (B u) (N u) (L u)}
    (he : ∀ u, L u = 0)
    (h : Seed.SP E (fun u ↦ .boundedFlow (g u) (P u))) :
    Seed.SP E (fun u ↦ .bit (decide (BoundedFlow (P u) 0))) := by
  have hz := flowsCyclePackingsAndMatchings_aux_identity h.snd.snd.fst.snd.snd.fst h.snd.snd.snd
  have hb := h.fst.len.all (R := fun u i ↦ (P u).balance i = 0) fun _ l hi ↦ by
    have t := (h.fst.pull l).get (i := fun i ↦ i.2) hi
    exact (t.eqQ (t.subQ t)).iff fun _ ↦ by simp
  exact (hb.conj hz).iff fun u ↦ by
    have bounds : ∀ j, (P u).lo j ≤ (0 : Fin (L u) → ℤ) j ∧
        (0 : Fin (L u) → ℤ) j ≤ (P u).hi j := by
      intro j
      exact False.elim (Nat.not_lt_zero j.val (he u ▸ j.isLt))
    rw [BoundedFlow, and_iff_right bounds]
    simp [ArcEndpoints.outflow, contribution, IP.evaluate, funext_iff, eq_comm]

private theorem flowsCyclePackingsAndMatchings_aux_packTest {P : ∀ u, Packing (B u) (N u) (L u)}
    (h : Seed.SP E (fun u ↦ .packInput (g u) (P u))) :
    Seed.SP E (fun u ↦ .bit (decide ((P u).Feasible ∅))) := by
  refine (flowsCyclePackingsAndMatchings_aux_identity h.fst.snd.snd.snd.fst h.snd).iff fun u ↦ ?_
  simp [flowsCyclePackingsAndMatchings_aux_packIff, flowsCyclePackingsAndMatchings_aux_binary,
    flowsCyclePackingsAndMatchings_aux_ones, ArcEndpoints.outflow, contribution, funext_iff]

private theorem flowsCyclePackingsAndMatchings_aux_matchTest {P : ∀ u, Bipartite (B u) (N u) (K u) (L u)}
    (h : Seed.SP E (fun u ↦ .perfectInput (g u) (P u))) :
    Seed.SP E (fun u ↦ .bit (decide ((P u).Feasible ∅))) := by
  have hz := flowsCyclePackingsAndMatchings_aux_identity h.snd.fst.snd.snd.fst h.snd.snd
  have hn := h.fst.fst.eq (Seed.Run.zero E)
  have hk := h.fst.snd.eq (Seed.Run.zero E)
  exact ((hn.conj hk).conj hz).iff fun u ↦ by
    have empty (k : ℕ) : (∀ _ : Fin k, False) ↔ k = 0 := by
      cases k <;> simp
    simp [Bipartite.Feasible, Bipartite.Perfect, ExistsUnique, empty]

end Edgeless

private structure flowsCyclePackingsAndMatchings_aux_Case (A : Type → ℕ → ℕ → Type) (H : NetGroup) where
  n : ℕ
  e : ℕ
  g : Fin (Fintype.card H.carrier) ≃ H.carrier
  P : A H.carrier n e

private structure flowsCyclePackingsAndMatchings_aux_BipartiteCase (H : NetGroup) where
  l : ℕ
  r : ℕ
  e : ℕ
  g : Fin (Fintype.card H.carrier) ≃ H.carrier
  P : Bipartite H.carrier l r e

local notation "NetCase" => flowsCyclePackingsAndMatchings_aux_Case
local notation "MatchCase" => flowsCyclePackingsAndMatchings_aux_BipartiteCase

private theorem flowsCyclePackingsAndMatchings_aux_flows :
    NetPrograms (NetCase Flow) (fun H i ↦ flowsCyclePackingsAndMatchings_aux_flowData (H := H) i.g i.P) := by
  constructor
  · intro H
    exact flowsCyclePackingsAndMatchings_aux_flowWords (H := H) (Ω := NetCase Flow H)
      (g := fun i ↦ i.g) (P := fun i ↦ i.P)
  · intro Ω A i E he
    exact Act.arg E he
  · intro Ω A i E h
    exact ⟨h.snd.snd.fst.snd.fst, h.snd.snd.fst.snd.snd.fst⟩
  · intro Ω A i E he h
    exact flowsCyclePackingsAndMatchings_aux_flowTest (B := fun u ↦ (A u).carrier)
      (P := fun u ↦ (i u).P) (g := fun u ↦ (i u).g) he h
  · intro Ω A i E h
    exact flowsCyclePackingsAndMatchings_aux_subProgram (B := fun u ↦ (A u).carrier)
      (P := fun u ↦ (i u).P) (g := fun u ↦ (i u).g) h
  · intro Ω A i E x h hx
    exact flowsCyclePackingsAndMatchings_aux_firstBlock (L := fun u ↦ (i u).e) (K := fun u ↦ (i u).e) (x := x)
      h.snd.fst.fst.len hx

private theorem flowsCyclePackingsAndMatchings_aux_packings :
    NetPrograms (NetCase Packing) (fun H i ↦ flowsCyclePackingsAndMatchings_aux_packData (H := H) i.g i.P) := by
  constructor
  · intro H
    exact flowsCyclePackingsAndMatchings_aux_packWords (H := H) (Ω := NetCase Packing H)
      (g := fun i ↦ i.g) (P := fun i ↦ i.P)
  · intro Ω A i E he
    exact Act.arg E he
  · intro Ω A i E h
    exact ⟨h.fst.snd.snd.fst, h.fst.snd.snd.snd.fst⟩
  · intro Ω A i E _ h
    exact flowsCyclePackingsAndMatchings_aux_packTest (B := fun u ↦ (A u).carrier)
      (P := fun u ↦ (i u).P) (g := fun u ↦ (i u).g) h
  · intro Ω A i E h
    exact flowsCyclePackingsAndMatchings_aux_packProgram (B := fun u ↦ (A u).carrier)
      (P := fun u ↦ (i u).P) (g := fun u ↦ (i u).g) h
  · intro Ω A i E x h hx
    exact flowsCyclePackingsAndMatchings_aux_mask
      (flowsCyclePackingsAndMatchings_aux_firstBlock (L := fun u ↦ (i u).e)
        (K := fun u ↦ (i u).n) (x := x) h.fst.snd.fst.fst.len hx)

private theorem flowsCyclePackingsAndMatchings_aux_matchings :
    NetPrograms MatchCase (fun H i ↦ flowsCyclePackingsAndMatchings_aux_matchData (H := H) i.g i.P) := by
  constructor
  · intro H
    exact flowsCyclePackingsAndMatchings_aux_matchWords (H := H) (Ω := MatchCase H)
      (g := fun i ↦ i.g) (P := fun i ↦ i.P)
  · intro Ω A i E he
    exact Act.arg E he
  · intro Ω A i E h
    exact ⟨h.snd.fst.snd.fst, h.snd.fst.snd.snd.fst⟩
  · intro Ω A i E _ h
    exact flowsCyclePackingsAndMatchings_aux_matchTest (B := fun u ↦ (A u).carrier)
      (P := fun u ↦ (i u).P) (g := fun u ↦ (i u).g) h
  · intro Ω A i E h
    exact flowsCyclePackingsAndMatchings_aux_matchProgram (B := fun u ↦ (A u).carrier)
      (P := fun u ↦ (i u).P) (g := fun u ↦ (i u).g) h
  · intro Ω A i E x _ hx
    exact flowsCyclePackingsAndMatchings_aux_mask (x := x) hx

end Reductions

/-- Corollary 9.6 (Flows, cycle packings, and matchings).
For fixed G, minimize a rational cost with a prescribed total label in deterministic strongly
polynomial time for integral flows with finite bounds, directed cycle packings and bipartite
perfect matchings. -/
theorem flowsCyclePackingsAndMatchings :
    (∃ flow : ICode, ∀ (G : Type) [AddCommGroup G] [Fintype G],
      ∃ c d : ℕ, ∀ {n e : ℕ} (g : Fin (Fintype.card G) ≃ G) (P : Flow G n e),
        SolvesNetwork Value.integerVector (BoundedFlow P) P.cost flow c d (n + e)
          (.boundedFlow g P)) ∧
    (∃ pack : ICode, ∀ (G : Type) [AddCommGroup G] [Fintype G],
      ∃ c d : ℕ, ∀ {n e : ℕ} (g : Fin (Fintype.card G) ≃ G) (P : Packing G n e),
        SolvesNetwork Value.mask P.Feasible P.cost pack c d (n + e) (.packInput g P)) ∧
    (∃ matchings : ICode, ∀ (G : Type) [AddCommGroup G] [Fintype G],
      ∃ c d : ℕ, ∀ {l r e : ℕ} (g : Fin (Fintype.card G) ≃ G) (P : Bipartite G l r e),
        SolvesNetwork Value.mask P.Feasible P.cost matchings c d (l + r + e)
          (.perfectInput g P)) := by
  obtain ⟨flow,hf⟩ := flowsCyclePackingsAndMatchings_aux_solve flowsCyclePackingsAndMatchings_aux_flows
  obtain ⟨pack,hp⟩ := flowsCyclePackingsAndMatchings_aux_solve flowsCyclePackingsAndMatchings_aux_packings
  obtain ⟨matchings,hm⟩ := flowsCyclePackingsAndMatchings_aux_solve flowsCyclePackingsAndMatchings_aux_matchings
  refine ⟨⟨flow,?_⟩,⟨pack,?_⟩,⟨matchings,?_⟩⟩
  · intro G add fin
    obtain ⟨c,d,h⟩ := hf ⟨G,add,fin⟩
    exact ⟨c,d,fun {n e} g P ↦ h ⟨n,e,g,P⟩⟩
  · intro G add fin
    obtain ⟨c,d,h⟩ := hp ⟨G,add,fin⟩
    exact ⟨c,d,fun {n e} g P ↦ h ⟨n,e,g,P⟩⟩
  · intro G add fin
    obtain ⟨c,d,h⟩ := hm ⟨G,add,fin⟩
    exact ⟨c,d,fun {l r e} g P ↦ h ⟨l,r,e,g,P⟩⟩

end GroupConstrainedIP

end GroupOptimization
