import GroupOptimization.DeltaModularIP.PlaneTopologyAndFlatWalls.Definitions.Tables

noncomputable section

namespace GroupOptimization.DeltaModularIP

open Module
open scoped Classical

namespace Disk

open Function (Bijective Injective Involutive Surjective comp_apply)
open GroupSFM.Machine hiding Small
open PlaneWall (Sphere)
open Interface (Operations)

section

open Shared Shared.WallGraph Shared.Torso

variable {V E : Type} {G : Graph V E} {Z X Y : Set V} {F : Set E}

variable {t : E → Set V} {c : Fin 4 → V} {n : ℕ} {s : Fin n → Set V}

namespace ruralDivisions_aux_instance

variable {i : ruralDivisions_aux_instance} {B b : ℕ} {M m : ℕ → ℕ}
    {split : Bool} {D : tests} {C F : i.node → i.node → ℤ} {K A : Set i.node}
    {x : i.node} {y : Fin i.u} {l : List i.node} {L : i.node → i.node → ℤ} {r : i.frames}

private theorem setup.enterIfResidual (h : i.setup B b M split D C F K) (same : i.fixed b M m)
    (origin : m 23 = x.1.val) (site : m 27 = y.val) (side : m 28 = x.2.toNat)
    (edge : i.arrive split x y ∈ i.neighbors split x)
    (state : i.activeStack split b m (A,r)) (size : r.length ≤ 2*i.u) (L : i.node → i.node → ℤ) :
    let z := i.arrive split x y
    let q := if z ∉ A ∧ F x z < C x z then (insert z A,(z,L,i.neighbors split z)::r) else (A,r)
    ∃ n, ruralDivisions_aux_effect (ruralDivisions_aux_instance.enterIfResidual split D) B m
      (ruralDivisions_aux_instance.enterIfResidual split D).length n ∧ i.fixed b M n ∧
      i.activeStack split b n q := by
  intro z q
  have unit := (h.tables same).unit
  have one : 1 ≤ B := by have := h.room; omega
  have live : 23 ≤ i.marks b + i.rank z := by
    have := h.lowBase
    unfold marks
    omega
  have seen := ruralDivisions_aux_expr.read.peek (h.address same site side) (.inr live)
    (state.visited z)
  unfold q ruralDivisions_aux_instance.enterIfResidual
  by_cases old : z ∈ A
  · rw [ite_eq_left old] at seen
    rw [ite_eq_right (show ¬ (z ∉ A ∧ F x z < C x z) from fun f ↦ f.1 old)]
    exact ⟨m,.right unit seen (.lit (by decide) one) le_rfl .empty unit,same,state⟩
  rw [ite_eq_right old] at seen
  obtain ⟨a,d,lft,rgt,iff⟩ := h.test m same x y origin side site edge
  by_cases lt : a < d
  · rw [ite_eq_left (And.intro old (iff.mp lt))]
    obtain ⟨n,run,kept,result⟩ := h.enter same site side state size L
    exact ⟨_,.left unit seen (.lit (by decide) one) (by decide) (.left unit lft rgt lt run),
      kept,result⟩
  rw [ite_eq_right (show ¬ (z ∉ A ∧ F x z < C x z) from fun f ↦ lt (iff.mpr f.2))]
  exact ⟨m,.left unit seen (.lit (by decide) one) (by decide)
    (.right unit lft rgt (le_of_not_gt lt) .empty unit),same,state⟩

private theorem activeStack.working (state : i.activeStack split b m (A,r))
    (lo : 49 ≤ b) {n : ℕ → ℕ} (keep : ∀ j, 29 ≤ j → n j = m j) :
    i.activeStack split b n (A,r) :=
  ⟨(keep 29 le_rfl).trans state.pointer,
    stack.keep state.saved (fun j hj _ ↦ keep _ (by omega)),
    marked.keep state.visited (fun j hj _ ↦ keep _ (by unfold marks at hj; omega))⟩

private theorem setup.inspect (h : i.setup B b M split D C F K) (same : i.fixed b M m)
    (state : i.activeStack split b m (A,(x,L,l)::r)) (size : r.length+1 ≤ 2*i.u)
    (top : i.slot split m 23 x l) (openEnd : x ∉ K) :
    ∃ n, ruralDivisions_aux_effect (inspectEntry split D) B m (inspectEntry split D).length n ∧
      i.fixed b M n ∧ i.activeStack split b n
        (ruralDivisions_aux_advance (i.neighbors split) C F K (A,(x,L,l)::r)) := by
  let a := b+6*(r.length+1)
  have lo := h.lowBase
  have base : b ≤ a := Nat.le_add_right ..
  have limit : a+6 ≤ i.marks b := by unfold marks a; omega
  have room : i.marks b ≤ B := (Nat.le_add_right _ _).trans h.high
  obtain ⟨p,look,kept,rest,next⟩ := top.look (h.tables same)
  have fixedP := same.temps (fun j hj ↦ kept j (by omega))
  have pstate := state.working lo (fun j hj ↦ kept j (by omega))
  have hp := h.tables fixedP
  have ptr : p 29 = a := pstate.pointer
  have test : ruralDivisions_aux_expr.read B p 7 (.peek (.lit 27)) (p 27) :=
    .peek (.lit (by decide) (by omega)) (by decide) rfl
  have bound : ruralDivisions_aux_expr.read B p 8 (.peek (.lit 4)) i.u :=
    .peek (.lit (by decide) (by omega)) (by decide) hp.vertices
  have stackP : i.stack split p b r := by
    have all := pstate.saved
    change i.stack split p b ((x,L,l)::r) at all
    rw [stack] at all
    exact all.2
  rcases next with ⟨rfl,eq⟩|⟨y,t,rfl,eq⟩
  · let d := b+6*r.length
    have drop := hp.pop (a := d) (by rw [ptr]; unfold d a; omega) (by unfold d; unfold a at limit; omega)
    have retain (j) (hj : j ≠ 29) : Function.update p 29 d j = p j :=
      Function.update_of_ne hj _ _
    simp only [ruralDivisions_aux_advance,ite_eq_right openEnd]
    refine ⟨_,look.seq (.right hp.unit test bound eq.ge drop
      ((retain 2 (by decide)).trans hp.unit)),fixedP.temps (fun j hj ↦ retain j (by omega)),
      Function.update_self ..,stackP.keep (fun j hj _ ↦ retain j (by omega)),?_⟩
    exact pstate.visited.keep (fun j hj _ ↦ retain j (by omega))
  have edge := top.subset List.mem_cons_self
  obtain ⟨n,store,hold,slot⟩ := hp.store rest ptr (h.low.trans base) (by omega)
  have fixN := fixedP.trans (n := n) (fun j _ hj ↦ hold j (by unfold past at hj; omega))
  have low (j) (hj : j ≤ 29) : n j = p j := hold j (.inl (by omega))
  have now : i.activeStack split b n (A,(x,L,t)::r) := by
    refine ⟨(low _ le_rfl).trans ptr,?_,pstate.visited.keep (fun j hj _ ↦ hold _ (by omega))⟩
    change i.stack split n b ((x,L,t)::r)
    rw [stack]
    exact ⟨slot,stackP.keep (fun j _ hj ↦ hold j (.inl hj))⟩
  obtain ⟨w,run,fixedW,final⟩ := h.enterIfResidual fixN ((low 23 (by decide)).trans rest.atV)
    ((low 27 (by decide)).trans eq) ((low 28 (by decide)).trans rest.side) edge now size
    (ruralDivisions_aux_push L x (i.arrive split x y))
  refine ⟨_,look.seq (.left hp.unit test bound (eq.trans_lt y.isLt) (store.seq run)),fixedW,?_⟩
  simp only [ruralDivisions_aux_advance,ite_eq_right openEnd]
  exact final

end ruralDivisions_aux_instance

namespace ruralDivisions_aux_instance

open Function (update)

variable {i : ruralDivisions_aux_instance} {B b : ℕ} {M m : ℕ → ℕ}
    {split : Bool} {D : tests} {C F : i.node → i.node → ℤ} {K : Set i.node}
    {q : ruralDivisions_aux_searchState i.node}

private theorem setup.signal (h : i.setup B b M split D C F K) (same : i.fixed b M m)
    (state : i.activeStack split b m q) (v : ℕ) (le : v ≤ 2) :
    ∃ n, ruralDivisions_aux_effect (searchSignal v) B m (searchSignal v).length n ∧
      i.fixed b M n ∧ i.activeStack split b n q ∧ n 27 = v := by
  have room := h.room
  have keep (j) (hj : j ≠ 27) : update m 27 v j = m j := Function.update_of_ne hj _ _
  refine ⟨update m 27 v, .assign (h.tables same).unit (.lit (by decide) (by omega))
    (.lit (by decide) (by omega)),same.temps (fun j hj ↦ keep _ (by omega)),?_,Function.update_self ..⟩
  cases q
  exact state.working h.lowBase (fun j hj ↦ keep j (by omega))

private theorem setup.advance (h : i.setup B b M split D C F K) (same : i.fixed b M m)
    (state : i.activeStack split b m q) (size : q.2.length ≤ 2*i.u) :
    ∃ n, ruralDivisions_aux_effect (stepCode split D) B m (stepCode split D).length n ∧
      i.fixed b M n ∧
      i.activeStack split b n (ruralDivisions_aux_advance (i.neighbors split) C F K q) ∧
      n 27 = if ruralDivisions_aux_finished K q then 0 else 2 := by
  have table := h.tables same
  have low := h.lowBase
  have room := h.room
  have ptr : m 30 = b := (same 30 (by decide) (.inl (by omega))).trans h.ptr
  have bottom : ruralDivisions_aux_expr.read B m 7 (.peek (.lit 30)) b :=
    .peek (.lit (by decide) (by omega)) (by decide) ptr
  have height : ruralDivisions_aux_expr.read B m 8 (.peek (.lit 29)) (b+6*q.2.length) :=
    .peek (.lit (by decide) (by omega)) (by decide) state.pointer
  rcases q with ⟨A,_ | ⟨⟨x,L,l⟩,r⟩⟩
  · obtain ⟨n,run,next,still,flag⟩ := h.signal same state 0 (by decide)
    simp only [ruralDivisions_aux_finished]
    exact ⟨n,.right table.unit bottom height (by simp) run (h.tables next).unit,next,still,by simp [flag]⟩
  have positive : b < b+6*(r.length+1) := by omega
  have high := h.high
  simp only [List.length_cons] at size
  have top := state.saved
  change i.slot split m (b+6*(r.length+1)) x l ∧ i.stack split m b r at top
  obtain ⟨p,fetch,keep,frame⟩ := table.restore top.1 state.pointer (h.low.trans positive.le)
    (by unfold past marks at high; omega)
  have fixP := same.temps (fun j hj ↦ keep j (by omega))
  have ready := state.working low (fun j hj ↦ keep _ (by omega))
  have hp := h.tables fixP
  have target := h.target p fixP x frame.atV frame.side
  have one : ruralDivisions_aux_expr.read B p 8 (.lit 1) 1 := .lit (by decide) (by omega)
  by_cases endHere : x ∈ K
  · obtain ⟨n,run,next,still,flag⟩ := h.signal fixP ready 0 (by decide)
    rw [ite_eq_left endHere] at target
    simp only [ruralDivisions_aux_finished,ruralDivisions_aux_advance,ite_eq_left endHere]
    exact ⟨n,.left table.unit bottom height positive
      (fetch.seq (.right hp.unit target one le_rfl run (h.tables next).unit)),next,still,by simp [flag,endHere]⟩
  obtain ⟨v,move,fixedV,new⟩ := h.inspect fixP ready size frame endHere
  obtain ⟨n,run,next,still,flag⟩ := h.signal fixedV new 2 le_rfl
  rw [ite_eq_right endHere] at target
  simp only [ruralDivisions_aux_finished]
  exact ⟨n,.left table.unit bottom height positive
    (fetch.seq (.left hp.unit target one (by decide) (move.seq run))),next,still,by simp [flag,endHere]⟩

private theorem fuel (i : ruralDivisions_aux_instance) (split : Bool) :
    ruralDivisions_aux_fuel (i.neighbors split) = 4*(i.u+i.m) := by
  have eq : ruralDivisions_aux_fuel (i.neighbors split) = ruralDivisions_aux_fuel (i.neighbors true) := by
    unfold ruralDivisions_aux_fuel
    exact Finset.sum_congr rfl fun x _ ↦ by simp [neighbors]
  rw [eq,splitNeighbors,ruralDivisions_aux_listSize,List.length_reverse,List.length_finRange,Fintype.card_fin]

end ruralDivisions_aux_instance

theorem ruralDivisions_aux_effect.loop {x y B d : ℕ}
    {a : ruralDivisions_aux_fragment} {m : ℕ → ℕ} {I : ℕ → (ℕ → ℕ) → Prop}
    (hx : x < 7 ∨ 23 ≤ x) (hy : y < 7 ∨ 23 ≤ y) (k : ℕ)
    (initial : I 0 m)
    (body : ∀ i ≤ k, ∀ v, I i v → ∃ w, ruralDivisions_aux_effect a B v d w ∧ I (i+1) w ∧
      (w x < w y ↔ i < k)) :
    ∃ n, ruralDivisions_aux_effect (a.againLT x y) B m ((k+1)*(d+1)) n ∧ I (k+1) n := by
  have advance (i : ℕ) (v : ℕ → ℕ) :
      ∃ w, i ≤ k → I i v → ruralDivisions_aux_effect a B v d w ∧ I (i+1) w ∧
        (w x < w y ↔ i < k) := by
    by_cases h : i ≤ k ∧ I i v
    · obtain ⟨w,hw⟩ := body i h.1 v h.2
      exact ⟨w,fun _ _ ↦ hw⟩
    exact ⟨v,fun a b ↦ (h ⟨a,b⟩).elim⟩
  choose f hf using advance
  let s : ℕ → ℕ → ℕ := Nat.rec m f
  have inv (i) (hi : i ≤ k+1) : I i (s i) := by
    induction i with
    | zero => exact initial
    | succ i ih => exact (hf i (s i) (by omega) (ih (by omega))).2.1
  have ok (i) (hi : i ≤ k) := hf i (s i) hi (inv i (by omega))
  refine ⟨s (k+1),?_,inv _ le_rfl⟩
  exact ruralDivisions_aux_effect.times (M := s) hx hy k (fun i hi ↦ (ok i hi).1)
    (fun i hi ↦ (ok i hi.le).2.2.mpr hi)
    (le_of_not_gt (fun bad ↦ (lt_irrefl k) ((ok k le_rfl).2.2.mp bad)))

namespace ruralDivisions_aux_instance

variable {i : ruralDivisions_aux_instance} {B b : ℕ} {M m : ℕ → ℕ}
    {split : Bool} {D : tests} {C F : i.node → i.node → ℤ} {K : Set i.node}

private def scanCode (split : Bool) (D : tests) := (stepCode split D).againLT 2 27

/-- The DFS used in the cut test of Graph Minors XIII (8.3). Each
nonfinal step consumes an incidence or removes an exhausted frame.
The final comparison is charged even when the source is a terminal. -/
private theorem setup.search (h : i.setup B b M split D C F K) (same : i.fixed b M m)
    (s : i.node)
    (init : i.activeStack split b m (ruralDivisions_aux_begin (i.neighbors split) F s)) :
    ∃ n, ruralDivisions_aux_effect (scanCode split D) B m
      ((4*(i.u+i.m)+1)*((stepCode split D).length+1)) n ∧ i.fixed b M n ∧
      i.activeStack split b n (ruralDivisions_aux_search (i.neighbors split) C F s K
        (ruralDivisions_aux_fuel (i.neighbors split))) := by
  let N := i.neighbors split
  let f := ruralDivisions_aux_advance N C F K
  let q := ruralDivisions_aux_search N C F s K
  let t := ruralDivisions_aux_fuel N
  have deadline : ruralDivisions_aux_finished K (q t) :=
    ruralDivisions_aux_deadline _ _ (ruralDivisions_aux_initialBudget N F s).le
  have hit : ∃ j, ruralDivisions_aux_finished K (q j) := ⟨t,deadline⟩
  let k := Nat.find hit
  have le : k ≤ t := Nat.find_min' hit deadline
  have endHere : ruralDivisions_aux_finished K (q k) := Nat.find_spec hit
  have advance (j) : q (j+1) = f (q j) := Function.iterate_succ_apply' _ _ _
  have stop : f (q k) = q k := by
    generalize q k = z at endHere ⊢
    rcases z with ⟨A,_ | ⟨⟨x,L,l⟩,r⟩⟩
    · rfl
    change x ∈ K at endHere
    simp [f,ruralDivisions_aux_advance,endHere]
  have final : q (k+1) = q t := by
    rw [advance,stop]
    conv_rhs => rw [← Nat.add_sub_of_le le,add_comm]
    change q k = f^[t-k+k] (ruralDivisions_aux_begin N F s)
    rw [Function.iterate_add_apply]
    exact (Function.iterate_fixed stop _).symm
  let I := fun j z ↦ i.fixed b M z ∧ i.activeStack split b z (q j)
  have body (j) (hj : j ≤ k) (v) (hv : I j v) :
      ∃ w, ruralDivisions_aux_effect (stepCode split D) B v (stepCode split D).length w ∧
        I (j+1) w ∧ (w 2 < w 27 ↔ j < k) := by
    have size : (q j).2.length ≤ 2*i.u := by
      simpa [node,mul_comm] using
        (ruralDivisions_aux_stackLength (N := N) (C := C) (F := F) (K := K) s j)
    obtain ⟨w,run,sameW,state,flag⟩ := h.advance hv.1 hv.2 size
    refine ⟨w,run,⟨sameW,by rw [advance]; exact state⟩,?_⟩
    rw [(h.tables sameW).unit,flag]
    rcases hj.eq_or_lt with eq|lt
    · subst j; simp [endHere]
    have openHere : ¬ ruralDivisions_aux_finished K (q j) := Nat.find_min hit lt
    simp [openHere,lt]
  obtain ⟨w,run,keep,done⟩ := ruralDivisions_aux_effect.loop
    (x := 2) (y := 27) (I := I) (by decide) (by decide) k ⟨same,init⟩ body
  rw [final] at done
  refine ⟨w,run.mono (Nat.mul_le_mul_right _ (Nat.succ_le_succ ?_)),keep,done⟩
  exact le.trans (i.fuel split).le

end ruralDivisions_aux_instance

namespace ruralDivisions_aux_instance

variable {i : ruralDivisions_aux_instance} {B b : ℕ} {M : ℕ → ℕ}
    {split : Bool} {D : tests} {C F : i.node → i.node → ℤ} {K : Set i.node}

def startSearch (split : Bool) :=
  (ruralDivisions_aux_assign (.lit 29) (.peek (.lit 30))).seq (enterNode split)

private theorem setup.initialize (h : i.setup B b M split D C F K)
    (s : i.node) (src : M 27 = s.1.val) (side : M 28 = (if split then !s.2 else s.2).toNat)
    (fresh : i.marked b M ∅) :
    ∃ n, ruralDivisions_aux_effect (startSearch split) B M (startSearch split).length n ∧
      i.fixed b M n ∧ i.activeStack split b n (ruralDivisions_aux_begin (i.neighbors split) F s) := by
  let p := Function.update M 29 b
  have room := h.room
  have lo := h.lowBase
  have first := ruralDivisions_aux_effect.assign h.data.unit
    (.lit (by decide) (show 29 ≤ B by omega))
    (.peek (.lit (by decide) (show 30 ≤ B by omega)) (by decide) h.ptr)
  have keep (j) (hj : j ≠ 29) : p j = M j := Function.update_of_ne hj _ _
  have same : i.fixed b M p := fun j hj _ ↦ keep _ (by omega)
  have blank : i.activeStack split b p (∅,[]) := by
    refine ⟨by simp [p],trivial,fresh.keep (fun j hj _ ↦ keep j ?_)⟩
    unfold marks at hj
    omega
  let x : i.node := (s.1,if split then !s.2 else s.2)
  have rev : i.arrive split x s.1 = s := by cases split <;> simp [arrive,x]
  obtain ⟨n,enter,fixedN,state⟩ := h.enter (x := x) (y := s.1) same
    ((keep 27 (by decide)).trans src) ((keep 28 (by decide)).trans side)
    blank (Nat.zero_le _) F
  rw [rev,show insert s (∅ : Set i.node) = {s} by ext; simp] at state
  exact ⟨n,first.seq enter,fixedN,state⟩

def findRoute (split : Bool) (D : tests) := (startSearch split).seq (scanCode split D)

def searchTime (split : Bool) (D : tests) (u m : ℕ) :=
  (startSearch split).length + ((4*(u+m)+1)*((stepCode split D).length+1))

theorem setup.findRoute (h : i.setup B b M split D C F K)
    (s : i.node) (src : M 27 = s.1.val) (side : M 28 = (if split then !s.2 else s.2).toNat)
    (fresh : i.marked b M ∅) :
    ∃ n, ruralDivisions_aux_effect (ruralDivisions_aux_instance.findRoute split D) B M
        (searchTime split D i.u i.m) n ∧ i.fixed b M n ∧
      i.activeStack split b n (ruralDivisions_aux_search (i.neighbors split) C F s K
        (ruralDivisions_aux_fuel (i.neighbors split))) := by
  obtain ⟨m,run,keep,init⟩ := h.initialize s src side fresh
  obtain ⟨n,scan,held,done⟩ := h.search keep s init
  exact ⟨n,run.seq scan,held,done⟩

end ruralDivisions_aux_instance

namespace ruralDivisions_aux_instance

open ruralDivisions_aux_expr (lit peek)
local infixl:65 " +ᵣ " => ruralDivisions_aux_expr.bin ruralDivisions_aux_alu.add
local infixl:65 " -ᵣ " => ruralDivisions_aux_expr.bin ruralDivisions_aux_alu.sub
local infixl:70 " *ᵣ " => ruralDivisions_aux_expr.bin ruralDivisions_aux_alu.mul

private def currentRank := lit 2 *ᵣ peek (lit 23) +ᵣ peek (lit 28)

private def orderedPair (x y : ruralDivisions_aux_expr) :=
  x *ᵣ (lit 2 *ᵣ peek (lit 4)) +ᵣ y

def countAt (x y : ruralDivisions_aux_expr) :=
  peek (peek (lit 34) +ᵣ orderedPair x y)

private def sameVertex :=
  lit 1 -ᵣ (peek (lit 23) -ᵣ peek (lit 27)) -ᵣ (peek (lit 27) -ᵣ peek (lit 23))

private def gateValue :=
  lit 4 *ᵣ peek (lit 28) +ᵣ ((lit 1 -ᵣ peek (lit 28)) *ᵣ sameVertex) *ᵣ
    (lit 1 +ᵣ lit 3 *ᵣ peek (peek (lit 32) +ᵣ peek (lit 23)))

def gates : tests where
  target := peek (peek (lit 33) +ᵣ currentRank)
  forward := countAt currentRank (candidate true)
  residual := countAt (candidate true) currentRank +ᵣ gateValue

private def pairRank (i : ruralDivisions_aux_instance) (x y : i.node) :=
  i.rank x * (2*i.u) + i.rank y

def cells (i : ruralDivisions_aux_instance) := (2*i.u)*(2*i.u)

private theorem pairRange (i : ruralDivisions_aux_instance) (x y : i.node) :
    i.pairRank x y < i.cells := by
  have h := Nat.mul_le_mul_right (2*i.u) (show i.rank x+1 ≤ 2*i.u from i.rankBound x)
  rw [Nat.add_mul,one_mul] at h
  have := i.rankBound y
  unfold pairRank cells
  omega

private theorem pairInj (i : ruralDivisions_aux_instance) {x y z w : i.node}
    (eq : i.pairRank x y = i.pairRank z w) : x = z ∧ y = w := by
  have lt (p q r t : i.node) (h : i.rank p < i.rank q) : i.pairRank p r < i.pairRank q t := by
    have le := Nat.mul_le_mul_right (2*i.u) (show i.rank p+1 ≤ i.rank q from h)
    rw [Nat.add_mul,one_mul] at le
    have := i.rankBound r
    unfold pairRank
    omega
  have same : x = z := i.rankInj (le_antisymm
    (le_of_not_gt fun h ↦ (lt z x w y h).ne eq.symm)
    (le_of_not_gt fun h ↦ (lt x z y w h).ne eq))
  subst z
  exact ⟨rfl,i.rankInj (Nat.add_left_cancel eq)⟩

variable {i : ruralDivisions_aux_instance} {s B : ℕ} {m : ℕ → ℕ}
    {x : i.node} {y : Fin i.u}

private theorem tables.current (h : i.tables B m) (hs : s ≤ 16)
    (origin : m 23 = x.1.val) (side : m 28 = x.2.toNat) :
    ruralDivisions_aux_expr.read B m s currentRank (i.rank x) := by
  have room := h.room
  unfold limit at room
  have := i.rankBound x
  unfold rank at *
  exact .plus (.times (.lit (by omega) (by omega))
    (.peek (.lit (by omega) (by omega)) (by decide) origin) (by omega))
    (.peek (.lit (by omega) (by omega)) (by decide) side) (by omega)

private theorem tables.next (h : i.tables B m) (hs : s ≤ 16)
    (site : m 27 = y.val) (side : m 28 = x.2.toNat) :
    ruralDivisions_aux_expr.read B m s (candidate true) (i.rank (i.arrive true x y)) := by
  have room := h.room
  unfold limit at room
  have := i.rankBound (i.arrive true x y)
  change ruralDivisions_aux_expr.read B m s _ (2*y.val+(i.arrive true x y).2.toNat)
  refine .plus (.times (.lit (by omega) (by omega))
    (.peek (.lit (by omega) (by omega)) (by decide) site) (by omega)) ?_
    (show i.rank (i.arrive true x y) ≤ B by omega)
  have eq : (i.arrive true x y).2.toNat = 1-x.2.toNat := by
    simp only [arrive,ite_true]
    cases x.2 <;> rfl
  rw [eq]
  exact .bin (.lit (by omega) (by omega))
    (.peek (.lit (by omega) (by omega)) (by decide) side) (by change 1-x.2.toNat ≤ B; omega)

end ruralDivisions_aux_instance

namespace ruralDivisions_aux_instance

variable {i : ruralDivisions_aux_instance} {s B : ℕ} {m : ℕ → ℕ}
    {x y : i.node} {X Y : ruralDivisions_aux_expr}

private theorem tables.readPair (h : i.tables B m) (hs : s ≤ 14)
    (space : i.cells ≤ B)
    (hx : ruralDivisions_aux_expr.read B m s X (i.rank x))
    (hy : ruralDivisions_aux_expr.read B m (s+1) Y (i.rank y)) :
    ruralDivisions_aux_expr.read B m s (orderedPair X Y) (i.pairRank x y) := by
  have room := h.room
  unfold limit at room
  have pair := (i.pairRange x y).le.trans space
  unfold pairRank at pair
  exact .plus (.times hx (.times (.lit (by omega) (by omega))
    (.peek (.lit (by omega) (by omega)) (by decide) h.vertices) (by omega)) (by omega)) hy pair

theorem tables.readCount (h : i.tables B m) (hs : s ≤ 13)
    (base : 49 ≤ m 34) (space : m 34+i.cells ≤ B)
    (hx : ruralDivisions_aux_expr.read B m (s+1) X (i.rank x))
    (hy : ruralDivisions_aux_expr.read B m (s+2) Y (i.rank y)) :
    ruralDivisions_aux_expr.read B m s (countAt X Y) (m (m 34+i.pairRank x y)) := by
  have := i.pairRange x y
  exact .peek (.plus (.peek (.lit (by omega) (by omega)) (by decide) rfl)
    (h.readPair (by omega) (by omega) hx hy) (by omega)) (.inr (by omega)) rfl

end ruralDivisions_aux_instance

theorem ruralDivisions_aux_expr.read.minus {s a b B : ℕ} {m : ℕ → ℕ}
    {x y : ruralDivisions_aux_expr} (l : ruralDivisions_aux_expr.read B m s x a)
    (r : ruralDivisions_aux_expr.read B m (s+1) y b) (le : a-b ≤ B) :
    ruralDivisions_aux_expr.read B m s (.bin .sub x y) (a-b) := .bin l r le

namespace ruralDivisions_aux_instance

variable {i : ruralDivisions_aux_instance} {B : ℕ} {m : ℕ → ℕ}
    {x : i.node} {y : Fin i.u} {Z : Set (Fin i.u)}

private theorem tables.sameVertex (h : i.tables B m) (x : i.node)
    (origin : m 23 = x.1.val) (site : m 27 = y.val) :
    ruralDivisions_aux_expr.read B m 11 ruralDivisions_aux_instance.sameVertex
      (if x.1 = y then 1 else 0) := by
  have room := h.room
  unfold limit at room
  have eq : (if x.1 = y then 1 else 0 : ℕ) =
      1-(x.1.val-y.val)-(y.val-x.1.val) := by split <;> omega
  rw [eq]
  exact .minus (.minus (.lit (by decide) (by omega))
    (.minus (.peek (.lit (by decide) (by omega)) (by decide) origin)
      (.peek (.lit (by decide) (by omega)) (by decide) site) (by omega)) (by omega))
    (.minus (.peek (.lit (by decide) (by omega)) (by decide) site)
      (.peek (.lit (by decide) (by omega)) (by decide) origin) (by omega)) (by omega)

private def capNat (Z : Set (Fin i.u)) (x : i.node) (y : Fin i.u) : ℕ :=
  4*x.2.toNat+((1-x.2.toNat)*(if x.1 = y then 1 else 0))*(1+3*(if x.1 ∈ Z then 0 else 1))

private theorem tables.capRead (h : i.tables B m) (lower : 49 ≤ m 32)
    (upper : m 32+i.u ≤ B) (status : ∀ j : Fin i.u, m (m 32+j.val) = if j ∈ Z then 0 else 1)
    (origin : m 23 = x.1.val) (side : m 28 = x.2.toNat) (site : m 27 = y.val) :
    ruralDivisions_aux_expr.read B m 9 gateValue (capNat Z x y) := by
  have room := h.room
  unfold limit at room
  have sideBound : x.2.toNat ≤ 1 := by cases x.2 <;> decide
  have hit : (1-x.2.toNat)*(if x.1 = y then 1 else 0 : ℕ) ≤ 1 := by split <;> simp <;> omega
  have val : (1+3*(if x.1 ∈ Z then 0 else 1 : ℕ)) ≤ 4 := by split <;> decide
  have le := Nat.mul_le_mul hit val
  exact .plus (.times (.lit (by decide) (by omega))
    (.peek (.lit (by decide) (by omega)) (by decide) side) (by omega))
    (.times (.times (.minus (.lit (by decide) (by omega))
        (.peek (.lit (by decide) (by omega)) (by decide) side) (by omega))
        (h.sameVertex x origin site) (by omega))
      (.plus (.lit (by decide) (by omega)) (.times (.lit (by decide) (by omega))
        (.peek (.plus (.peek (.lit (by decide) (by omega)) (by decide) rfl)
          (.peek (.lit (by decide) (by omega)) (by decide) origin) (by omega))
          (.inr (by omega)) (status x.1)) (by omega)) (by omega)) (by omega)) (by omega)

end ruralDivisions_aux_instance

namespace ruralDivisions_aux_instance

private theorem capCorrect {i : ruralDivisions_aux_instance} (Z : Set (Fin i.u))
    (x : i.node) (y : Fin i.u) (edge : i.arrive true x y ∈ i.neighbors true x) :
    (capNat Z x y : ℤ) = ruralDivisions_aux_capacity i.graph Z x (i.arrive true x y) := by
  have incident : y ∈ i.incident x.1 := by
    obtain ⟨v,hv,eq⟩ := List.mem_map.mp edge
    have eq' : v = y := congrArg Prod.fst eq
    exact eq' ▸ hv
  have adj : x.1 = y ∨ Adj i.graph.tail i.graph.head Set.univ x.1 y := by
    rw [rowOrder,ruralDivisions_aux_neighbors] at incident
    rcases List.mem_cons.mp incident with eq|mem
    · exact .inl eq.symm
    right
    rcases List.mem_append.mp mem with l|r
    · obtain ⟨e,he,eq⟩ := List.mem_map.mp l
      exact ⟨e,trivial,.inl ⟨by simpa using (List.mem_filter.mp he).2,eq⟩⟩
    obtain ⟨e,he,eq⟩ := List.mem_map.mp r
    exact ⟨e,trivial,.inr ⟨eq,by simpa using (List.mem_filter.mp he).2⟩⟩
  cases h : x.2
  · by_cases e : x.1 = y
    · by_cases z : x.1 ∈ Z <;> simp [capNat,ruralDivisions_aux_capacity,arrive,h,← e,z]
    simp [capNat,ruralDivisions_aux_capacity,arrive,h,e]
  simp [capNat,ruralDivisions_aux_capacity,arrive,h,adj]

/-- Unsigned counters record the two directions separately. The difference
is the skew flow on the split graph. -/
structure tally (i : ruralDivisions_aux_instance) (m : ℕ → ℕ) (p d : ℕ)
    (F : i.node → i.node → ℤ) : Prop where
  eq : ∀ x y, F x y = (m (p+i.pairRank x y) : ℤ) - m (p+i.pairRank y x)
  le : ∀ x y, m (p+i.pairRank x y) ≤ d

structure splitInput (i : ruralDivisions_aux_instance) (B b : ℕ) (m : ℕ → ℕ)
    (Z : Set (Fin i.u)) (K : Set i.node) (F : i.node → i.node → ℤ) (d : ℕ) : Prop where
  data : i.tables B m
  low : i.limit ≤ b
  high : i.past b ≤ B
  ptr : m 30 = b
  start : m 31 = i.marks b
  statusBase : i.past b ≤ m 32
  statusEnd : m 32+i.u ≤ B
  status : ∀ x : Fin i.u, m (m 32+x.val) = if x ∈ Z then 0 else 1
  termBase : i.past b ≤ m 33
  termEnd : m 33+2*i.u ≤ B
  target : ∀ x : i.node, m (m 33+i.rank x) = if x ∈ K then 1 else 0
  countBase : i.past b ≤ m 34
  countEnd : m 34+i.cells ≤ B
  flow : i.tally m (m 34) d F
  bound : d+4 ≤ B

end ruralDivisions_aux_instance

namespace ruralDivisions_aux_instance

variable {i : ruralDivisions_aux_instance} {B b d : ℕ} {m n : ℕ → ℕ}
    {Z : Set (Fin i.u)} {K : Set i.node} {F : i.node → i.node → ℤ}

private theorem splitInput.keep (h : i.splitInput B b m Z K F d) (same : i.fixed b m n) :
    i.splitInput B b n Z K F d := by
  have lo := h.low
  have low : 49 ≤ b := by unfold limit at lo; omega
  have high : b ≤ i.past b := by unfold past marks; omega
  have data := h.data.change (n := n) (fun j hj ↦ same j (by omega) (by omega))
  have fixed (j) (hj : i.past b ≤ j) : n j = m j := same _ (.inr (by omega)) (.inr hj)
  have reg (j) (hj : 29 < j) (le : j ≤ 34) : n j = m j := same j (.inr hj) (.inl (by omega))
  have eq32 := reg 32 (by decide) (by decide)
  have eq33 := reg 33 (by decide) (by decide)
  have eq34 := reg 34 (by decide) (by decide)
  refine ⟨data,lo,h.high,(reg _ (by decide) (by decide)).trans h.ptr,
    (reg _ (by decide) (by decide)).trans h.start,?_,?_,?_,?_,?_,?_,?_,?_,?_,h.bound⟩
  · rw [eq32]; exact h.statusBase
  · rw [eq32]; exact h.statusEnd
  · intro x
    rw [eq32,fixed _ (h.statusBase.trans (Nat.le_add_right ..)),h.status]
  · rw [eq33]; exact h.termBase
  · rw [eq33]; exact h.termEnd
  · intro x
    rw [eq33,fixed _ (h.termBase.trans (Nat.le_add_right ..)),h.target]
  · rw [eq34]; exact h.countBase
  · rw [eq34]; exact h.countEnd
  rw [eq34]
  have eq (x y) : n (m 34+i.pairRank x y) = m (m 34+i.pairRank x y) :=
    fixed _ (h.countBase.trans (Nat.le_add_right ..))
  exact ⟨fun x y ↦ by rw [eq,eq,h.flow.eq],fun x y ↦ (eq x y).trans_le (h.flow.le x y)⟩

private theorem splitInput.setup (h : i.splitInput B b m Z K F d) :
    i.setup B b m true gates (ruralDivisions_aux_capacity i.graph Z) F K := by
  have lo : 49 ≤ i.past b := by
    have e := h.low
    unfold limit at e
    unfold past marks
    omega
  refine ⟨h.data,h.low,h.high,h.ptr,h.start,?_,?_⟩
  · intro n same x origin side
    have q := h.keep same
    have floor := q.termBase
    have ceil := q.termEnd
    have bound := i.rankBound x
    exact .peek (.plus (.peek (.lit (by decide) (by omega)) (by decide) rfl)
      (q.data.current (by decide) origin side) (by omega)) (.inr (by omega)) (q.target x)
  intro n same x y origin side site edge
  have q := h.keep same
  let z := i.arrive true x y
  have low := lo.trans q.countBase
  have high := q.countEnd
  have eq := capCorrect Z x y edge
  have cap : capNat Z x y ≤ 4 := by
    have hc := (ruralDivisions_aux_capacityBounds i.graph Z x (i.arrive true x y)).2
    omega
  have small := q.flow.le z x
  have lim := q.bound
  refine ⟨n (n 34+i.pairRank x z), n (n 34+i.pairRank z x)+capNat Z x y,
    q.data.readCount (by decide) low high (q.data.current (by decide) origin side)
      (q.data.next (by decide) site side),
    .plus (q.data.readCount (by decide) low high (q.data.next (by decide) site side)
      (q.data.current (by decide) origin side))
      (q.data.capRead (lo.trans q.statusBase) q.statusEnd q.status origin side site) (by omega),?_⟩
  change _ ↔ F x z < ruralDivisions_aux_capacity i.graph Z x z
  rw [q.flow.eq]
  change (capNat Z x y : ℤ) = ruralDivisions_aux_capacity i.graph Z x z at eq
  omega

end ruralDivisions_aux_instance

namespace ruralDivisions_aux_instance

open Function (update)

variable {i : ruralDivisions_aux_instance} {p d : ℕ} {m n : ℕ → ℕ} {F : i.node → i.node → ℤ}

theorem tally.keep (h : i.tally m p d F)
    (fixed : ∀ j, p ≤ j → j < p+i.cells → n j = m j) : i.tally n p d F := by
  have eq (x y) : n (p+i.pairRank x y) = m (p+i.pairRank x y) :=
    fixed _ (Nat.le_add_right ..) (Nat.add_lt_add_left (i.pairRange x y) _)
  exact ⟨fun x y ↦ by rw [eq,eq,h.eq],fun x y ↦ (eq x y).trans_le (h.le x y)⟩

theorem tally.zero (i : ruralDivisions_aux_instance)
    (blank : ∀ j, p ≤ j → j < p+i.cells → m j = 0) : i.tally m p 0 (fun _ _ ↦ 0) := by
  have clear (x y) : m (p+i.pairRank x y) = 0 :=
    blank _ (Nat.le_add_right ..) (Nat.add_lt_add_left (i.pairRange x y) _)
  exact ⟨fun x y ↦ by simp [clear],fun x y ↦ (clear x y).le⟩

private theorem tally.mono (h : i.tally m p d F) {d' : ℕ} (le : d ≤ d') :
    i.tally m p d' F := ⟨h.eq,fun x y ↦ (h.le x y).trans le⟩

/-- A forward unit increments one directed counter. The opposite entry
of the skew flow decreases without any further write. -/
private theorem tally.push (h : i.tally m p d F) (x y : i.node) :
    let j := p+i.pairRank x y
    i.tally (update m j (m j+1)) p (d+1) (ruralDivisions_aux_push F x y) := by
  intro j
  have updateEq (a b : i.node) :
      update m j (m j+1) (p+i.pairRank a b) =
        m (p+i.pairRank a b) + if (a,b) = (x,y) then 1 else 0 := by
    by_cases eq : (a,b) = (x,y)
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
      simp [j]
    have ne : p+i.pairRank a b ≠ j := fun e ↦ eq
      (Prod.ext (i.pairInj (Nat.add_left_cancel e)).1 (i.pairInj (Nat.add_left_cancel e)).2)
    simp [ne,eq]
  constructor
  · intro a b
    rw [updateEq,updateEq,ruralDivisions_aux_push,h.eq]
    have flip : (b,a) = (x,y) ↔ (a,b) = (y,x) := by simp [and_comm]
    have rev : (if (b,a) = (x,y) then 1 else 0 : ℕ) =
        (if (a,b) = (y,x) then 1 else 0 : ℕ) := by simp only [flip]
    rw [rev]
    split_ifs <;> omega
  intro a b
  rw [updateEq]
  exact Nat.add_le_add (h.le a b) (by split <;> decide)

end ruralDivisions_aux_instance

namespace ruralDivisions_aux_instance

open Function (update)
open ruralDivisions_aux_expr (lit peek)
local infixl:65 " +ᵣ " => ruralDivisions_aux_expr.bin ruralDivisions_aux_alu.add
local infixl:70 " *ᵣ " => ruralDivisions_aux_expr.bin ruralDivisions_aux_alu.mul

private def frameRank (k : ℕ) :=
  lit 2 *ᵣ peek (peek (lit 23) +ᵣ lit k) +ᵣ peek (peek (lit 23) +ᵣ lit (k+5))

private def replayAddr := peek (lit 34) +ᵣ orderedPair (frameRank 0) (frameRank 6)

private def replayStep :=
  (ruralDivisions_aux_assign replayAddr (peek replayAddr +ᵣ lit 1)).seq
    (ruralDivisions_aux_assign (lit 23) (peek (lit 23) +ᵣ lit 6))

variable {i : ruralDivisions_aux_instance} {a B p b s d : ℕ} {m n : ℕ → ℕ}
    {x y : i.node} {F : i.node → i.node → ℤ}
    {l r : List i.node} {split : Bool}

private theorem slot.rankRead (h : i.tables B m) (ptr : m 23 = a)
    (low : 49 ≤ a) (room : a+12 ≤ B) (hs : s ≤ 15)
    {k : ℕ} (le : k ≤ 6) (frame : i.slot split m (a+k) x l) :
    ruralDivisions_aux_expr.read B m s (frameRank k) (i.rank x) := by
  have size := h.room
  unfold limit at size
  have := i.rankBound x
  unfold rank at *
  have side : m (a+(k+5)) = x.2.toNat := by rw [← Nat.add_assoc]; exact frame.side
  exact .plus (.times (.lit (by omega) (by omega))
    (.peek (.plus (.peek (.lit (by omega) (by omega)) (by decide) ptr)
      (.lit (by omega) (by omega)) (by omega)) (.inr (by omega)) frame.atV) (by omega))
    (.peek (.plus (.peek (.lit (by omega) (by omega)) (by decide) ptr)
      (.lit (by omega) (by omega)) (by omega)) (.inr (by omega)) side) (by omega)

private theorem tables.replayAddr (h : i.tables B m) (ptr : m 23 = a)
    (low : 49 ≤ a) (room : a+12 ≤ B) (hs : s ≤ 8) (base : m 34 = p)
    (space : p+i.cells ≤ B)
    (left : i.slot split m a x l) (right : i.slot split m (a+6) y r) :
    ruralDivisions_aux_expr.read B m s ruralDivisions_aux_instance.replayAddr (p+i.pairRank x y) := by
  have := i.pairRange x y
  exact .plus (.peek (.lit (by omega) (by omega)) (by decide) base)
    (h.readPair (by omega) (by omega)
      (slot.rankRead h ptr low room (by omega) (k := 0) (by decide) left)
      (slot.rankRead h ptr low room (by omega) (k := 6) (by decide) right)) (by omega)

private theorem tables.replayStep (h : i.tables B m) (ptr : m 23 = a)
    (low : 49 ≤ a) (room : a+12 ≤ B) (base : m 34 = p) (lo : 49 ≤ p)
    (space : p+i.cells ≤ B) (budget : d+1 ≤ B)
    (left : i.slot split m a x l) (right : i.slot split m (a+6) y r)
    (flow : i.tally m p d F) :
    ∃ w, ruralDivisions_aux_effect ruralDivisions_aux_instance.replayStep B m
        ruralDivisions_aux_instance.replayStep.length w ∧
      w 23 = a+6 ∧ i.tally w p (d+1) (ruralDivisions_aux_push F x y) ∧
      ∀ j, j ≠ 23 → j < p ∨ p+i.cells ≤ j → w j = m j := by
  let j := p+i.pairRank x y
  let v := update m j (m j+1)
  have last : j < p+i.cells := Nat.add_lt_add_left (i.pairRange x y) _
  have start : p ≤ j := Nat.le_add_right ..
  have keep (k) (le : k < p) : v k = m k := Function.update_of_ne (by omega) _ _
  have bound : m j ≤ d := flow.le x y
  have addr (s) (hs : s ≤ 8) := h.replayAddr ptr low room (s := s) hs base space left right
  have write := ruralDivisions_aux_effect.assign h.unit (addr 7 (by decide))
    (.plus (.peek (addr 8 le_rfl) (.inr (show 23 ≤ j by omega)) rfl)
      (.lit (by decide) (show 1 ≤ B by omega)) (show m j+1 ≤ B by omega))
  have advance := ruralDivisions_aux_effect.assign ((keep 2 (by omega)).trans h.unit)
    (.lit (by decide) (show 23 ≤ B by omega))
    (.plus (.peek (.lit (by decide) (show 23 ≤ B by omega)) (by decide)
      ((keep 23 (by omega)).trans ptr)) (.lit (by decide) (show 6 ≤ B by omega)) (by omega))
  refine ⟨_,write.seq advance,Function.update_self ..,(flow.push x y).keep ?_,?_⟩
  · intro k le _
    exact Function.update_of_ne (by omega) _ _
  intro k ne off
  exact (Function.update_of_ne ne _ v).trans (Function.update_of_ne (show k ≠ j by omega) _ _)

end ruralDivisions_aux_instance

namespace ruralDivisions_aux_instance

variable {i : ruralDivisions_aux_instance} {b : ℕ} {m : ℕ → ℕ}
    {r : i.frames} {split : Bool}

/-- The first j edges of the augmenting path occupy the last j+1 entries
of the stack, since the most recently discovered vertex is at the front. -/
private def prefixFlow (F : i.node → i.node → ℤ) (r : i.frames) (j : ℕ) :=
  ruralDivisions_aux_replay F ((r.drop (r.length-(j+1))).map Prod.fst)

private theorem prefixFlow.start (F : i.node → i.node → ℤ) (r : i.frames) :
    prefixFlow F r 0 = F := by
  have le : ((r.drop (r.length-(0+1))).map Prod.fst).length ≤ 1 := by
    rw [List.length_map,List.length_drop]
    omega
  unfold prefixFlow
  generalize (r.drop (r.length-(0+1))).map Prod.fst = l at le ⊢
  rcases l with _|⟨x,_|⟨y,t⟩⟩
  · rfl
  · rfl
  simp at le

private theorem stack.drop (h : i.stack split m b r) (k : ℕ) :
    i.stack split m b (r.drop k) := by
  induction k generalizing r with
  | zero => exact h
  | succ k ih =>
    rcases r with _|⟨⟨x,L,l⟩,t⟩
    · trivial
    exact ih (r := t) h.2

private theorem stack.pair (h : i.stack split m b r)
    (F : i.node → i.node → ℤ) (j : ℕ) (hj : j+2 ≤ r.length) :
    ∃ x y l s, i.slot split m (b+6*(j+1)) x l ∧
      i.slot split m (b+6*(j+1)+6) y s ∧
      prefixFlow F r (j+1) = ruralDivisions_aux_push (prefixFlow F r j) x y := by
  let k := r.length-(j+1+1)
  have len : (r.drop k).length = j+2 := by rw [List.length_drop]; unfold k; omega
  have frames := h.drop k
  have old : r.drop (r.length-(j+1)) = (r.drop k).drop 1 := by
    rw [List.drop_drop,show k+1 = r.length-(j+1) by unfold k; omega]
  unfold prefixFlow
  rw [old,show r.length-(j+1+1) = k from rfl]
  generalize r.drop k = t at len frames ⊢
  rcases t with _|⟨⟨y,N,s⟩,_|⟨⟨x,L,l⟩,u⟩⟩
  · simp at len
  · simp at len
  simp only [List.length_cons,Nat.succ.injEq] at len
  rw [stack,stack,List.length_cons] at frames
  exact ⟨x,y,l,s,by rw [← len]; exact frames.2.1,
    by rw [show b+6*(j+1)+6 = b+6*(u.length+1+1) by omega]; exact frames.1,rfl⟩

end ruralDivisions_aux_instance

section

open ruralDivisions_aux_expr (lit peek)

def ruralDivisions_aux_selectTime (x y : ruralDivisions_aux_expr) (t : ℕ) :=
  (x.emit 7).length + ((y.emit 8).length + (t+3))

def ruralDivisions_aux_whileLT (x y : ℕ) (a : ruralDivisions_aux_fragment) :=
  ruralDivisions_aux_select (peek (lit x)) (peek (lit y)) (a.againLT x y) .empty

/-- A counted loop with a guard before the first iteration. In particular an
empty interval incurs only the cost of reading the bounds and branching. -/
theorem ruralDivisions_aux_effect.whileLT {x y B d : ℕ}
    {a : ruralDivisions_aux_fragment} {m : ℕ → ℕ} {I : ℕ → (ℕ → ℕ) → Prop}
    (hx : x < 7 ∨ 23 ≤ x) (hy : y < 7 ∨ 23 ≤ y)
    (bx : x ≤ B) (by' : y ≤ B) (unit : m 2 = 1) (k : ℕ)
    (initial : I 0 m)
    (guard : ∀ j ≤ k, ∀ v, I j v → (v x < v y ↔ j < k))
    (body : ∀ j < k, ∀ v, I j v → ∃ w, ruralDivisions_aux_effect a B v d w ∧ I (j+1) w) :
    ∃ n, ruralDivisions_aux_effect (ruralDivisions_aux_whileLT x y a) B m
      (ruralDivisions_aux_selectTime (peek (lit x)) (peek (lit y)) (k*(d+1))) n ∧ I k n := by
  have l : ruralDivisions_aux_expr.read B m 7 (peek (lit x)) (m x) :=
    .peek (.lit (by decide) bx) hx rfl
  have r : ruralDivisions_aux_expr.read B m 8 (peek (lit y)) (m y) :=
    .peek (.lit (by decide) by') hy rfl
  have test := guard 0 (Nat.zero_le _) _ initial
  cases k with
  | zero =>
    rw [Nat.zero_mul]
    exact ⟨_,.selectRight unit l r (le_of_not_gt (fun h ↦ Nat.lt_irrefl _ (test.mp h))) .empty unit,
      initial⟩
  | succ k =>
    have step (j) (hj : j ≤ k) (v) (hv : I j v) :
        ∃ w, ruralDivisions_aux_effect a B v d w ∧ I (j+1) w ∧ (w x < w y ↔ j < k) := by
      obtain ⟨w,run,inv⟩ := body j (Nat.lt_succ_of_le hj) v hv
      exact ⟨w,run,inv,(guard (j+1) (by omega) w inv).trans Nat.succ_lt_succ_iff⟩
    obtain ⟨n,run,inv⟩ := ruralDivisions_aux_effect.loop hx hy k initial step
    refine ⟨n,?_,inv⟩
    apply (ruralDivisions_aux_effect.selectLeft unit l r (test.mpr (Nat.succ_pos _)) run).mono
    unfold ruralDivisions_aux_selectTime
    omega

end

namespace ruralDivisions_aux_instance

open Function (update)
open ruralDivisions_aux_expr (lit peek)

private def replayInit :=
  ruralDivisions_aux_assign (lit 23) (.bin .add (peek (lit 30)) (lit 6))

private def replayCode := replayInit.seq (ruralDivisions_aux_whileLT 23 29 replayStep)

def replayTime (u : ℕ) := replayInit.length +
  ruralDivisions_aux_selectTime (peek (lit 23)) (peek (lit 29)) (2*u*(replayStep.length+1))

variable {i : ruralDivisions_aux_instance} {b B p d : ℕ} {m : ℕ → ℕ} {r : i.frames}
    {F : i.node → i.node → ℤ}

/-- Only the flow counters and the replay cursor may change. This also
preserves the cut marks when the search finishes with an empty stack. -/
private def replayFixed (i : ruralDivisions_aux_instance) (p : ℕ) (m n : ℕ → ℕ) :=
  ∀ j, j ≠ 23 → j < p ∨ p+i.cells ≤ j → n j = m j

private theorem tables.replay (h : i.tables B m)
    (base : m 30 = b) (low : i.limit ≤ b) (above : i.past b ≤ p)
    (ptr : m 34 = p) (space : p+i.cells ≤ B) (budget : d+2*i.u ≤ B)
    (top : m 29 = b+6*r.length) (stacked : i.stack true m b r)
    (size : r.length ≤ 2*i.u) (flow : i.tally m p d F) :
    ∃ n, ruralDivisions_aux_effect replayCode B m (replayTime i.u) n ∧
      i.replayFixed p m n ∧ i.tally n p (d+2*i.u) (ruralDivisions_aux_replay F (r.map Prod.fst)) := by
  have lo : 49 ≤ b := by unfold limit at low; omega
  have room : b+6*(2*i.u+2) ≤ p := by unfold past marks at above; omega
  let v₀ := update m 23 (b+6)
  have init : ruralDivisions_aux_effect replayInit B m replayInit.length v₀ :=
    .assign h.unit (.lit (by decide) (by omega))
      (.plus (.peek (.lit (by decide) (by omega)) (by decide) base)
        (.lit (by decide) (by omega)) (by omega))
  let I (j : ℕ) (v : ℕ → ℕ) :=
    i.replayFixed p m v ∧ v 23 = b+6*(j+1) ∧ i.tally v p (d+j) (prefixFlow F r j)
  have start : I 0 v₀ := by
    refine ⟨fun j hj _ ↦ Function.update_of_ne hj _ _,Function.update_self ..,?_⟩
    rw [prefixFlow.start]
    exact flow.keep (fun j hj _ ↦ Function.update_of_ne (by omega) _ _)
  have guard (j) (_ : j ≤ r.length-1) (v) (inv : I j v) : v 23 < v 29 ↔ j < r.length-1 := by
    rw [inv.2.1,inv.1 29 (by decide) (.inl (by omega)),top]
    omega
  have body (j) (hj : j < r.length-1) (v) (inv : I j v) :
      ∃ w, ruralDivisions_aux_effect ruralDivisions_aux_instance.replayStep B v
        ruralDivisions_aux_instance.replayStep.length w ∧ I (j+1) w := by
    have data : i.tables B v := h.change (fun z hz ↦ inv.1 z (by omega) (.inl (by omega)))
    have saved : i.stack true v b r :=
      stacked.keep (fun z hz hz' ↦ inv.1 z (by omega) (.inl (by omega)))
    obtain ⟨x,y,l,s,left,right,next⟩ := saved.pair F j (by omega)
    obtain ⟨w,run,cursor,new,keep⟩ := data.replayStep inv.2.1 (by omega) (by omega)
      ((inv.1 34 (by decide) (.inl (by omega))).trans ptr) (by omega) space
      (d := d+j) (by omega) left right inv.2.2
    refine ⟨w,run,fun z ne outside ↦ (keep z ne outside).trans (inv.1 z ne outside),by omega,?_⟩
    rw [next,← Nat.add_assoc]
    exact new
  obtain ⟨n,loop,keep,_,new⟩ := ruralDivisions_aux_effect.whileLT
    (B := B) (x := 23) (y := 29) (I := I) (by decide) (by decide) (by omega) (by omega)
    (show v₀ 2 = 1 by simp [v₀,h.unit]) (r.length-1) start guard body
  refine ⟨n,init.seq (loop.mono ?_),keep,?_⟩
  · unfold ruralDivisions_aux_selectTime
    exact Nat.add_le_add_left (Nat.add_le_add_left (Nat.add_le_add_right
      (Nat.mul_le_mul_right _ (show r.length-1 ≤ 2*i.u by omega)) _) _) _
  unfold prefixFlow at new
  rw [show r.length-(r.length-1+1) = 0 by omega,List.drop_zero] at new
  exact new.mono (by omega)

end ruralDivisions_aux_instance

section

open Function (update)
open ruralDivisions_aux_expr (lit peek)
open ruralDivisions_aux_fragment (seq)

def ruralDivisions_aux_incr (a : ℕ) :=
  ruralDivisions_aux_assign (lit a) (.bin .add (peek (lit a)) (lit 1))

theorem ruralDivisions_aux_effect.incr {B a t : ℕ} {m : ℕ → ℕ}
    (one : m 2 = 1) (live : a < 7 ∨ 23 ≤ a) (room : a ≤ B)
    (value : m a = t) (le : t+1 ≤ B) :
    ruralDivisions_aux_effect (ruralDivisions_aux_incr a) B m (ruralDivisions_aux_incr a).length
      (update m a (t+1)) :=
  .assign one (.lit (by decide) room)
    (.plus (.peek (.lit (by decide) room) live value) (.lit (by decide) (by omega)) le)

def ruralDivisions_aux_clearStep :=
  seq (ruralDivisions_aux_assign (peek (lit 23)) (lit 0)) (ruralDivisions_aux_incr 23)

def ruralDivisions_aux_clear :=
  ruralDivisions_aux_whileLT 23 24 ruralDivisions_aux_clearStep

def ruralDivisions_aux_clearTime (k : ℕ) :=
  ruralDivisions_aux_selectTime (peek (lit 23)) (peek (lit 24))
    (k*(ruralDivisions_aux_clearStep.length+1))

theorem ruralDivisions_aux_effect.clear {B a k : ℕ} {m : ℕ → ℕ}
    (one : m 2 = 1) (low : 25 ≤ a) (room : a+k ≤ B)
    (first : m 23 = a) (last : m 24 = a+k) :
    ∃ n, ruralDivisions_aux_effect ruralDivisions_aux_clear B m
      (ruralDivisions_aux_clearTime k) n ∧ (∀ j, a ≤ j → j < a+k → n j = 0) ∧
      ∀ j, j ≠ 23 → j < a ∨ a+k ≤ j → n j = m j := by
  let I (l : ℕ) (v : ℕ → ℕ) := v 23 = a+l ∧ (∀ j, a ≤ j → j < a+l → v j = 0) ∧
    ∀ j, j ≠ 23 → j < a ∨ a+k ≤ j → v j = m j
  have start : I 0 m := ⟨first,by intros; omega,fun _ _ _ ↦ rfl⟩
  have test (l) (_ : l ≤ k) (v) (inv : I l v) : v 23 < v 24 ↔ l < k := by
    rw [inv.1,inv.2.2 24 (by decide) (.inl (by omega)),last]
    omega
  have step (l) (hl : l < k) (v) (inv : I l v) :
      ∃ w, ruralDivisions_aux_effect ruralDivisions_aux_clearStep B v
        ruralDivisions_aux_clearStep.length w ∧ I (l+1) w := by
    have unit := (inv.2.2 2 (by decide) (.inl (by omega))).trans one
    let p := update v (a+l) 0
    have keep (j) (hj : j ≠ a+l) : p j = v j := Function.update_of_ne hj _ _
    have set := ruralDivisions_aux_effect.assign unit
      (.peek (.lit (by decide) (show 23 ≤ B by omega)) (by decide) inv.1)
      (.lit (by decide) (Nat.zero_le _))
    have advance := ruralDivisions_aux_effect.incr (a := 23) (B := B) ((keep 2 (by omega)).trans unit)
      (by decide) (by omega) ((keep 23 (by omega)).trans inv.1) (by omega)
    refine ⟨_,set.seq advance,by rw [Function.update_self]; omega,?_,?_⟩
    · intro j lo hi
      rw [Function.update_of_ne (show j ≠ 23 by omega)]
      by_cases eq : j = a+l
      · rw [eq]; exact Function.update_self ..
      exact (keep j eq).trans (inv.2.1 j lo (by omega))
    intro j ne outside
    exact (Function.update_of_ne ne _ p).trans
      ((keep j (by omega)).trans (inv.2.2 j ne outside))
  obtain ⟨n,run,_,clear,keep⟩ := ruralDivisions_aux_effect.whileLT
    (B := B) (x := 23) (y := 24) (I := I) (by decide) (by decide) (by omega) (by omega)
    one k start test step
  exact ⟨n,run,clear,keep⟩

end

namespace ruralDivisions_aux_instance

open Function (update)
open ruralDivisions_aux_expr (lit peek)
open ruralDivisions_aux_fragment (seq)

def markBounds :=
  seq (ruralDivisions_aux_assign (lit 23) (peek (lit 31)))
    (ruralDivisions_aux_assign (lit 24) (.bin .add (peek (lit 31)) (.bin .mul (lit 2) (peek (lit 4)))))

def clearMarks := seq markBounds ruralDivisions_aux_clear

def clearTime (u : ℕ) := markBounds.length + ruralDivisions_aux_clearTime (2*u)

variable {i : ruralDivisions_aux_instance} {B b : ℕ} {m : ℕ → ℕ}

theorem tables.clearMarks (h : i.tables B m) (low : i.limit ≤ b)
    (space : i.past b ≤ B) (addr : m 31 = i.marks b) :
    ∃ n, ruralDivisions_aux_effect ruralDivisions_aux_instance.clearMarks B m (clearTime i.u) n ∧
      i.fixed b m n ∧ i.marked b n ∅ := by
  have lo : 49 ≤ b := by unfold limit at low; omega
  have start : b ≤ i.marks b := Nat.le_add_right ..
  unfold past at space
  let p := update m 23 (i.marks b)
  let v := update p 24 (i.marks b+2*i.u)
  have hp : i.tables B p := h.write (.inl (by decide)) _
  have hv : i.tables B v := hp.write (.inl (by decide)) _
  have left := ruralDivisions_aux_effect.assign h.unit
    (.lit (by decide) (show 23 ≤ B by omega))
    (.peek (.lit (by decide) (show 31 ≤ B by omega)) (by decide) addr)
  have next : p 31 = i.marks b := (Function.update_of_ne (by decide) _ _).trans addr
  have right := ruralDivisions_aux_effect.assign hp.unit
    (.lit (by decide) (show 24 ≤ B by omega))
    (.plus (.peek (.lit (by decide) (show 31 ≤ B by omega)) (by decide) next)
      (.times (.lit (by decide) (show 2 ≤ B by omega))
        (.peek (.lit (by decide) (show 4 ≤ B by omega)) (by decide) hp.vertices)
        (by omega)) space)
  obtain ⟨n,clear,zero,keep⟩ := ruralDivisions_aux_effect.clear hv.unit (by omega) space
    (by simp [v,p]) (Function.update_self ..)
  refine ⟨n,(left.seq right).seq clear,?_,?_⟩
  · intro j live off
    unfold past at off
    exact (keep j (by omega) (by omega)).trans
      ((Function.update_of_ne (show j ≠ 24 by omega) _ p).trans
        (Function.update_of_ne (show j ≠ 23 by omega) _ m))
  intro x
  have := i.rankBound x
  rw [zero _ (by omega) (by omega),if_neg (Set.notMem_empty _)]

private def loadSide (tag : Bool) :=
  seq (ruralDivisions_aux_assign (lit 27) (peek (lit 35)))
    (ruralDivisions_aux_assign (lit 28) (lit tag.toNat))

def loadSource := loadSide false

private theorem tables.loadSide (h : i.tables B m) (b : ℕ) (tag : Bool) :
    ∃ n, ruralDivisions_aux_effect (ruralDivisions_aux_instance.loadSide tag) B m
      (ruralDivisions_aux_instance.loadSide tag).length n ∧ i.fixed b m n ∧
      n 27 = m 35 ∧ n 28 = tag.toNat ∧ ∀ j, 29 ≤ j → n j = m j := by
  have room := h.room
  unfold limit at room
  let p := update m 27 (m 35)
  have hp : i.tables B p := h.write (.inl (by decide)) _
  have load := ruralDivisions_aux_effect.assign h.unit (.lit (by decide) (show 27 ≤ B by omega))
    (.peek (.lit (by decide) (show 35 ≤ B by omega)) (by decide) rfl)
  have side := ruralDivisions_aux_effect.assign hp.unit (.lit (by decide) (show 28 ≤ B by omega))
    (.lit (by decide) (show tag.toNat ≤ B by cases tag <;> simp <;> omega))
  have keep (j) (hj : j < 27 ∨ 28 < j) : update p 28 tag.toNat j = m j :=
    (Function.update_of_ne (by omega) _ p).trans (Function.update_of_ne (by omega) _ m)
  exact ⟨_,load.seq side,fun j live _ ↦ keep j (by omega),by simp [p],
    Function.update_self ..,fun j hj ↦ keep j (by omega)⟩

theorem tables.loadSource (h : i.tables B m) (b : ℕ) :
    ∃ n, ruralDivisions_aux_effect ruralDivisions_aux_instance.loadSource B m
      ruralDivisions_aux_instance.loadSource.length n ∧ i.fixed b m n ∧
      n 27 = m 35 ∧ n 28 = 0 ∧ ∀ j, 29 ≤ j → n j = m j :=
  h.loadSide b false

end ruralDivisions_aux_instance

namespace ruralDivisions_aux_instance

def augmentAt (exit : Bool) :=
  ((clearMarks.seq (loadSide (!exit))).seq (findRoute true gates)).seq replayCode

private def augment := augmentAt true

def augmentAtTime (exit : Bool) (u m : ℕ) :=
  (clearTime u + (loadSide (!exit)).length) + (searchTime true gates u m + replayTime u)

private def augmentTime := augmentAtTime true

/-- The adjacency lists, rim, core and source stay fixed in all four
augmentations. Only the working stack, marks and flow counts can change. -/
private def stable (i : ruralDivisions_aux_instance) (b p : ℕ) (m n : ℕ → ℕ) :=
  ∀ j, (j < 23 ∨ 29 < j) → (j < b ∨ i.past b ≤ j) →
    (j < p ∨ p+i.cells ≤ j) → n j = m j

private def answer (i : ruralDivisions_aux_instance) (b p d : ℕ) (n : ℕ → ℕ) :
    ruralDivisions_aux_result i.node → Prop
  | .inl A => n 29 = b ∧ i.marked b n A
  | .inr F => b < n 29 ∧ i.tally n p d F

variable {i : ruralDivisions_aux_instance} {B b p d : ℕ} {m n w : ℕ → ℕ}
    {Z : Set (Fin i.u)} {K : Set i.node} {F : i.node → i.node → ℤ}

private theorem stable.refl : i.stable b p m m := fun _ _ _ _ ↦ rfl

private theorem stable.trans (h : i.stable b p m n) (g : i.stable b p n w) : i.stable b p m w :=
  fun j a k l ↦ (g j a k l).trans (h j a k l)

private theorem splitInput.findAt (h : i.splitInput B b m Z K F d) (exit : Bool)
    (v : Fin i.u) (src : m 35 = v.val) :
    ∃ n, ruralDivisions_aux_effect ((clearMarks.seq (loadSide (!exit))).seq (findRoute true gates)) B m
      ((clearTime i.u + (loadSide (!exit)).length) + searchTime true gates i.u i.m) n ∧ i.fixed b m n ∧
      i.activeStack true b n (ruralDivisions_aux_search (i.neighbors true)
        (ruralDivisions_aux_capacity i.graph Z) F (v,exit) K
        (ruralDivisions_aux_fuel (i.neighbors true))) := by
  have low := h.low
  have lo : 49 ≤ b := by unfold limit at low; omega
  obtain ⟨p,zero,same,blank⟩ := h.data.clearMarks low h.high h.start
  obtain ⟨q,load,keep,site,side,held⟩ := (h.keep same).data.loadSide b (!exit)
  have fixedQ := same.trans keep
  have clean : i.marked b q ∅ := blank.keep (fun j hj _ ↦ held j (by unfold marks at hj; omega))
  have origin : q 27 = v.val :=
    site.trans ((same 35 (by decide) (.inl (by omega))).trans src)
  obtain ⟨n,run,kept,state⟩ := (h.keep fixedQ).setup.findRoute (v,exit) origin side clean
  exact ⟨n,(zero.seq load).seq run,fixedQ.trans kept,state⟩

private theorem answer.fromSaved {q : ruralDivisions_aux_searchState i.node}
    (saved : ruralDivisions_aux_saved F q.2)
    (top : n 29 = b+6*q.2.length) (visited : i.marked b n q.1)
    (flow : i.tally n p d (ruralDivisions_aux_replay F (q.2.map Prod.fst))) :
    i.answer b p d n (ruralDivisions_aux_readSearch q) := by
  rcases q with ⟨A,_ | ⟨⟨x,L,l⟩,r⟩⟩
  · exact ⟨top,visited⟩
  change b < n 29 ∧ i.tally n p d L
  rw [ruralDivisions_aux_saved] at saved
  rw [saved.1]
  refine ⟨?_,flow⟩
  rw [top]
  simp only [List.length_cons]
  omega

/-- Graph Minors XIII (8.3). A failed augmentation returns the reachable
side of a cut. A successful augmentation leaves exactly the flow of the
top frame in the counter array. -/
theorem splitInput.augmentAt (h : i.splitInput B b m Z K F d) (exit : Bool)
    (v : Fin i.u) (src : m 35 = v.val) (room : d+2*i.u ≤ B) :
    ∃ n, ruralDivisions_aux_effect (ruralDivisions_aux_instance.augmentAt exit) B m
      (augmentAtTime exit i.u i.m) n ∧ i.stable b (m 34) m n ∧
      i.answer b (m 34) (d+2*i.u) n (ruralDivisions_aux_round (i.neighbors true)
        (ruralDivisions_aux_capacity i.graph Z) (v,exit) K (.inr F)) := by
  let N := i.neighbors true
  let C := ruralDivisions_aux_capacity i.graph Z
  let t := ruralDivisions_aux_fuel N
  let q := ruralDivisions_aux_search N C F (v,exit) K t
  have size : q.2.length ≤ 2*i.u := by
    simpa [node,mul_comm] using
      (ruralDivisions_aux_stackLength (N := N) (C := C) (F := F) (K := K) (v,exit) t)
  have saved : ruralDivisions_aux_saved F q.2 := ruralDivisions_aux_saved.search (v,exit) t
  have low := h.low
  have lo : 49 ≤ b := by unfold limit at low; omega
  obtain ⟨z,run,hold,state⟩ := h.findAt exit v src
  have new := h.keep hold
  have ptr : z 34 = m 34 := hold 34 (by decide) (.inl (by omega))
  obtain ⟨n,replay,keep,flow⟩ := new.data.replay new.ptr low new.countBase rfl
    new.countEnd room state.pointer state.saved size new.flow
  have top : n 29 = b+6*q.2.length := by
    have above := new.countBase
    unfold past marks at above
    exact (keep 29 (by decide) (.inl (by omega))).trans state.pointer
  have visited : i.marked b n q.1 :=
    state.visited.keep (fun j hj endJ ↦ keep j (by unfold marks at hj; omega)
      (.inl (endJ.trans_le new.countBase)))
  rw [ptr] at keep flow
  refine ⟨n,?_,fun j live off outside ↦ (keep j (by omega) outside).trans (hold j live off),
    answer.fromSaved (q := q) saved top visited flow⟩
  unfold ruralDivisions_aux_instance.augmentAt augmentAtTime
  exact (run.seq replay).mono (by omega)

private theorem splitInput.augment (h : i.splitInput B b m Z K F d)
    (v : Fin i.u) (src : m 35 = v.val) (room : d+2*i.u ≤ B) :
    ∃ n, ruralDivisions_aux_effect ruralDivisions_aux_instance.augment B m
      (augmentTime i.u i.m) n ∧ i.stable b (m 34) m n ∧
      i.answer b (m 34) (d+2*i.u) n (ruralDivisions_aux_round (i.neighbors true)
        (ruralDivisions_aux_capacity i.graph Z) (v,true) K (.inr F)) :=
  h.augmentAt true v src room

end ruralDivisions_aux_instance

namespace ruralDivisions_aux_instance

open ruralDivisions_aux_expr (peek lit)

private def tryAugment :=
  ruralDivisions_aux_select (peek (lit 30)) (peek (lit 29)) augment .empty

private def tryTime (u m : ℕ) :=
  ruralDivisions_aux_selectTime (peek (lit 30)) (peek (lit 29)) (augmentTime u m)

private def rounds : ℕ → ruralDivisions_aux_fragment
  | 0 => .empty
  | k+1 => (rounds k).seq tryAugment

variable {i : ruralDivisions_aux_instance} {b p d B : ℕ} {m n : ℕ → ℕ}
    {Z : Set (Fin i.u)} {K : Set i.node} {F : i.node → i.node → ℤ}

theorem stable.cell (h : i.stable b p m n)
    (low : i.limit ≤ b) (high : i.past b ≤ p)
    (j : ℕ) (live : j < 23 ∨ 29 < j) (le : j < i.limit) : n j = m j := by
  unfold past marks at high
  exact h j live (.inl (by omega)) (.inl (by omega))

theorem splitInput.resumeFrom {F₀ : i.node → i.node → ℤ} {d₀ : ℕ}
    (h : i.splitInput B b m Z K F₀ d₀)
    (before : m 32+i.u ≤ m 34) (rim : m 33+2*i.u ≤ m 34)
    (same : i.stable b (m 34) m n) (flow : i.tally n (m 34) d F)
    (space : d+4 ≤ B) : i.splitInput B b n Z K F d := by
  have reg := same.cell h.low h.countBase
  have eq32 := reg 32 (by decide) (by unfold limit; omega)
  have eq33 := reg 33 (by decide) (by unfold limit; omega)
  have eq34 := reg 34 (by decide) (by unfold limit; omega)
  have lo : 49 ≤ i.past b := by
    have le := h.low
    unfold limit at le
    unfold past marks
    omega
  have data : i.tables B n :=
    h.data.change (fun j hj ↦ reg j (by omega) (by unfold limit at *; omega))
  refine ⟨data,h.low,h.high,(reg 30 (by decide) (by unfold limit; omega)).trans h.ptr,
    (reg 31 (by decide) (by unfold limit; omega)).trans h.start,?_,?_,?_,?_,?_,?_,?_,?_,?_,space⟩
  · rw [eq32]; exact h.statusBase
  · rw [eq32]; exact h.statusEnd
  · intro x
    have floor := h.statusBase
    rw [eq32,same _ (by omega) (.inr (by omega)) (.inl (by omega)),h.status]
  · rw [eq33]; exact h.termBase
  · rw [eq33]; exact h.termEnd
  · intro x
    have floor := h.termBase
    have := i.rankBound x
    rw [eq33,same _ (by omega) (.inr (by omega)) (.inl (by omega)),h.target]
  · rw [eq34]; exact h.countBase
  · rw [eq34]; exact h.countEnd
  rw [eq34]
  exact flow

private theorem splitInput.resume
    (h : i.splitInput B b m Z K (fun _ _ ↦ 0) 0)
    (before : m 32+i.u ≤ m 34) (rim : m 33+2*i.u ≤ m 34)
    (same : i.stable b (m 34) m n) (flow : i.tally n (m 34) d F)
    (space : d+4 ≤ B) : i.splitInput B b n Z K F d :=
  h.resumeFrom before rim same flow space

/-- After the first failed augmentation the top and bottom pointers
coincide. Further attempts then preserve the same cut without a search. -/
private theorem splitInput.solve
    (h : i.splitInput B b m Z K (fun _ _ ↦ 0) 0)
    (before : m 32+i.u ≤ m 34) (rim : m 33+2*i.u ≤ m 34)
    (v : Fin i.u) (src : m 35 = v.val) (start : b < m 29)
    (k : ℕ) (space : k*(2*i.u)+4 ≤ B) :
    ∃ n, ruralDivisions_aux_effect (rounds k) B m (k*tryTime i.u i.m) n ∧
      i.stable b (m 34) m n ∧
      i.answer b (m 34) (k*(2*i.u)) n (ruralDivisions_aux_solve (i.neighbors true)
        (ruralDivisions_aux_capacity i.graph Z) (v,true) K k) := by
  induction k with
  | zero =>
    rw [Nat.zero_mul,Nat.zero_mul]
    exact ⟨_,.empty,.refl,start,h.flow⟩
  | succ k ih =>
    rw [Nat.succ_mul] at space
    obtain ⟨n,run,same,result⟩ := ih (by omega)
    have reg := same.cell h.low h.countBase
    have bd := h.data.room
    have minB : 49 ≤ B := by unfold limit at bd; omega
    have ptr := (reg 30 (by decide) (by unfold limit; omega)).trans h.ptr
    have one := (reg 2 (by decide) (by unfold limit; omega)).trans h.data.unit
    have source := (reg 35 (by decide) (by unfold limit; omega)).trans src
    have eq34 := reg 34 (by decide) (by unfold limit; omega)
    have l : ruralDivisions_aux_expr.read B n 7 (peek (lit 30)) b :=
      .peek (.lit (by decide) (by omega)) (by decide) ptr
    have r : ruralDivisions_aux_expr.read B n 8 (peek (lit 29)) (n 29) :=
      .peek (.lit (by decide) (by omega)) (by decide) rfl
    let N := i.neighbors true
    let C := ruralDivisions_aux_capacity i.graph Z
    rw [Nat.succ_mul k (tryTime i.u i.m),Nat.succ_mul k (2*i.u),ruralDivisions_aux_solve,Function.iterate_succ_apply']
    change ∃ w, ruralDivisions_aux_effect ((rounds k).seq tryAugment) B m _ w ∧
      i.stable b (m 34) m w ∧ i.answer b (m 34) _ w
        (ruralDivisions_aux_round N C (v,true) K (ruralDivisions_aux_solve N C (v,true) K k))
    change i.answer b (m 34) _ n (ruralDivisions_aux_solve N C (v,true) K k) at result
    cases eq : ruralDivisions_aux_solve N C (v,true) K k with
    | inl A =>
      rw [eq,answer] at result
      refine ⟨n,run.seq ?_,same,result⟩
      unfold tryAugment tryTime ruralDivisions_aux_selectTime
      apply (ruralDivisions_aux_effect.selectRight one l r result.1.le .empty one).mono
      omega
    | inr G =>
      rw [eq,answer] at result
      have current := h.resume before rim same result.2 (by omega)
      obtain ⟨w,step,keep,next⟩ := current.augment v source (by omega)
      rw [eq34] at keep next
      refine ⟨w,run.seq ?_,same.trans keep,next⟩
      unfold tryAugment tryTime ruralDivisions_aux_selectTime
      apply (ruralDivisions_aux_effect.selectLeft one l r result.1 step).mono
      omega

end ruralDivisions_aux_instance

namespace ruralDivisions_aux_instance

open Function (update)
open ruralDivisions_aux_expr (lit peek)
open ruralDivisions_aux_fragment (seq)
local infixl:65 " +ᵣ " => ruralDivisions_aux_expr.bin ruralDivisions_aux_alu.add
local infixl:65 " -ᵣ " => ruralDivisions_aux_expr.bin ruralDivisions_aux_alu.sub
local infixl:70 " *ᵣ " => ruralDivisions_aux_expr.bin ruralDivisions_aux_alu.mul

def status (i : ruralDivisions_aux_instance) (m : ℕ → ℕ) (a : ℕ)
    (Z : Set (Fin i.u)) := ∀ x : Fin i.u, m (a+x.val) = if x ∈ Z then 0 else 1

def statusAddr := peek (lit 32) +ᵣ peek (lit 23)

def exitAddr := peek (lit 31) +ᵣ (lit 2 *ᵣ peek (lit 23) +ᵣ lit 1)

private def trimStep :=
  seq (ruralDivisions_aux_assign statusAddr
    (lit 1 -ᵣ ((lit 1 -ᵣ peek statusAddr) -ᵣ peek exitAddr))) (ruralDivisions_aux_incr 23)

private def trimCode :=
  seq (ruralDivisions_aux_assign (lit 23) (lit 0)) (ruralDivisions_aux_whileLT 23 4 trimStep)

private def trimTime (u : ℕ) :=
  (ruralDivisions_aux_assign (lit 23) (lit 0)).length +
    ruralDivisions_aux_selectTime (peek (lit 23)) (peek (lit 4)) (u*(trimStep.length+1))

variable {i : ruralDivisions_aux_instance} {B b a : ℕ} {m : ℕ → ℕ}
    {Z : Set (Fin i.u)} {A : Set i.node}

private theorem tables.trimStep (h : i.tables B m)
    (low : i.limit ≤ b) (above : i.past b ≤ a) (room : a+i.u ≤ B)
    (start : m 31 = i.marks b) (ptr : m 32 = a)
    (j : Fin i.u) (cursor : m 23 = j.val)
    (old : m (a+j.val) = if j ∈ Z then 0 else 1)
    (reach : i.marked b m A) :
    ∃ n, ruralDivisions_aux_effect ruralDivisions_aux_instance.trimStep B m
        ruralDivisions_aux_instance.trimStep.length n ∧ n 23 = j.val+1 ∧
      n (a+j.val) = (if j ∈ Z \ ruralDivisions_aux_exits A then 0 else 1) ∧
      ∀ k, k ≠ 23 → k ≠ a+j.val → n k = m k := by
  have lo : 49 ≤ b := by unfold limit at low; omega
  have floor : b ≤ i.marks b := Nat.le_add_right ..
  unfold past at above
  have read (s : ℕ) (hs : s ≤ 15) :
      ruralDivisions_aux_expr.read B m s statusAddr (a+j.val) :=
    .plus (.peek (.lit (by omega) (by omega)) (by decide) ptr)
      (.peek (.lit (by omega) (by omega)) (by decide) cursor) (by omega)
  let x : i.node := (j,true)
  have bound := i.rankBound x
  have raw := bound
  unfold rank at raw
  have addr : ruralDivisions_aux_expr.read B m 10 exitAddr (i.marks b+i.rank x) :=
    .plus (.peek (.lit (by decide) (by omega)) (by decide) start)
      (.plus (.times (.lit (by decide) (by omega))
        (.peek (.lit (by decide) (by omega)) (by decide) cursor) (by omega))
        (.lit (by decide) (by omega)) (by omega)) (by omega)
  let flag : ℕ := if j ∈ Z then 0 else 1
  let seen : ℕ := if x ∈ A then 1 else 0
  let value := 1-((1-flag)-seen)
  have eq : value = if j ∈ Z \ ruralDivisions_aux_exits A then 0 else 1 := by
    by_cases hl : j ∈ Z <;> by_cases hr : (j,true) ∈ A <;>
      simp [value,flag,seen,x,ruralDivisions_aux_exits,hl,hr]
  have val : ruralDivisions_aux_expr.read B m 8
      (lit 1 -ᵣ ((lit 1 -ᵣ peek statusAddr) -ᵣ peek exitAddr)) value := by
    have floor' : 49 ≤ i.marks b + i.rank x := by omega
    exact .minus (.lit (by decide) (by omega))
      (.minus (.minus (.lit (by decide) (by omega))
        (.peek (read 10 (by decide)) (.inr (by omega)) old) (by omega))
        (.peek addr (.inr (by omega)) (reach x)) (by omega)) (by omega)
  let v := update m (a+j.val) value
  have same (k) (ne : k ≠ a+j.val) : v k = m k := Function.update_of_ne ne _ _
  have changeBit := ruralDivisions_aux_effect.assign h.unit (read 7 (by decide)) val
  have advance := ruralDivisions_aux_effect.incr (B := B) (a := 23)
    ((same 2 (by omega)).trans h.unit) (by decide) (by omega)
    ((same 23 (by omega)).trans cursor) (by omega)
  refine ⟨_,changeBit.seq advance,Function.update_self ..,?_,?_⟩
  · exact (Function.update_of_ne (show a+j.val ≠ 23 by omega) _ v).trans
      ((Function.update_self ..).trans eq)
  exact fun k ne off ↦ (Function.update_of_ne ne _ v).trans (same k off)

end ruralDivisions_aux_instance

namespace ruralDivisions_aux_instance

open Function (update)

variable {i : ruralDivisions_aux_instance} {B b a : ℕ} {m : ℕ → ℕ}
    {Z : Set (Fin i.u)} {A : Set i.node}

/-- Update exactly the vertices whose exit halves are on the reachable
side of the cut. Earlier deletions remain marked. -/
private theorem tables.trim (h : i.tables B m)
    (low : i.limit ≤ b) (above : i.past b ≤ a) (room : a+i.u ≤ B)
    (start : m 31 = i.marks b) (ptr : m 32 = a)
    (old : i.status m a Z) (reach : i.marked b m A) :
    ∃ n, ruralDivisions_aux_effect trimCode B m (trimTime i.u) n ∧
      i.status n a (Z \ ruralDivisions_aux_exits A) ∧
      ∀ j, j ≠ 23 → j < a ∨ a+i.u ≤ j → n j = m j := by
  have lo : 49 ≤ b := by unfold limit at low; omega
  have sep : b ≤ i.past b := by unfold past marks; omega
  let T := Z \ ruralDivisions_aux_exits A
  let I (k : ℕ) (v : ℕ → ℕ) := v 23 = k ∧
    (∀ x : Fin i.u, x.val < k → v (a+x.val) = if x ∈ T then 0 else 1) ∧
    ∀ j, j ≠ 23 → j < a ∨ a+k ≤ j → v j = m j
  let v₀ := update m 23 0
  have init := ruralDivisions_aux_effect.assign h.unit (.lit (by decide) (show 23 ≤ B by omega))
    (.lit (by decide) (Nat.zero_le _))
  have zero : I 0 v₀ :=
    ⟨Function.update_self ..,fun _ h ↦ (Nat.not_lt_zero _ h).elim,
      fun _ ne _ ↦ Function.update_of_ne ne _ _⟩
  have test (k) (_ : k ≤ i.u) (v) (inv : I k v) : v 23 < v 4 ↔ k < i.u := by
    rw [inv.1,inv.2.2 4 (by decide) (.inl (by omega)),h.vertices]
  have body (k) (hk : k < i.u) (v) (inv : I k v) :
      ∃ w, ruralDivisions_aux_effect ruralDivisions_aux_instance.trimStep B v
        ruralDivisions_aux_instance.trimStep.length w ∧ I (k+1) w := by
    let x : Fin i.u := ⟨k,hk⟩
    have data : i.tables B v := h.change (fun j hj ↦ inv.2.2 j (by omega) (.inl (by omega)))
    have kept := reach.keep (n := v) (fun j hj hj' ↦
      inv.2.2 j (by unfold marks at hj; omega) (.inl (by omega)))
    obtain ⟨w,run,cursor,bit,keep⟩ := data.trimStep low above room
      ((inv.2.2 31 (by decide) (.inl (by omega))).trans start)
      ((inv.2.2 32 (by decide) (.inl (by omega))).trans ptr) x inv.1
      ((inv.2.2 (a+k) (by omega) (.inr le_rfl)).trans (old x)) kept
    have coord : x.val = k := rfl
    refine ⟨w,run,cursor,?_,?_⟩
    · intro y hy
      by_cases eq : y = x
      · subst y; exact bit
      have ne : y.val ≠ x.val := fun e ↦ eq (Fin.ext e)
      exact (keep _ (by omega) (by omega)).trans (inv.2.1 y (by omega))
    intro j ne off
    exact (keep _ ne (by omega)).trans (inv.2.2 _ ne (by omega))
  obtain ⟨n,run,_,bits,keep⟩ := ruralDivisions_aux_effect.whileLT
    (B := B) (x := 23) (y := 4) (I := I) (by decide) (by decide) (by omega) (by omega)
    (show v₀ 2 = 1 by simp [v₀,h.unit]) i.u zero test body
  refine ⟨n,init.seq run,fun x ↦ ?_,keep⟩
  by_cases hx : x ∈ T
  · exact (bits x x.isLt).trans ((ite_eq_left hx).trans (ite_eq_left hx).symm)
  exact (bits x x.isLt).trans ((ite_eq_right hx).trans (ite_eq_right hx).symm)

end ruralDivisions_aux_instance

namespace ruralDivisions_aux_instance

open ruralDivisions_aux_expr (peek lit)

private def trimIfCut := ruralDivisions_aux_select (peek (lit 30)) (peek (lit 29)) .empty trimCode

private def trimIfTime (u : ℕ) :=
  ruralDivisions_aux_selectTime (peek (lit 30)) (peek (lit 29)) (trimTime u)

private def testLive := (rounds 4).seq trimIfCut

private def testLiveTime (u m : ℕ) := 4*tryTime u m + trimIfTime u

variable {i : ruralDivisions_aux_instance} {b p B d a : ℕ} {m : ℕ → ℕ}
    {Z : Set (Fin i.u)} {K : Set i.node} {r : ruralDivisions_aux_result i.node}

private theorem answer.trim (result : i.answer b p d m r) (h : i.tables B m)
    (low : i.limit ≤ b) (above : i.past b ≤ a) (room : a+i.u ≤ B)
    (base : m 30 = b) (start : m 31 = i.marks b) (ptr : m 32 = a)
    (old : i.status m a Z) :
    ∃ n, ruralDivisions_aux_effect trimIfCut B m (trimIfTime i.u) n ∧
      i.status n a (ruralDivisions_aux_trimResult Z r) ∧
      ∀ j, j ≠ 23 → j < a ∨ a+i.u ≤ j → n j = m j := by
  have bd := h.room
  have floor : 49 ≤ b := by unfold limit at low; omega
  have high : b ≤ a := by unfold past marks at above; omega
  have l : ruralDivisions_aux_expr.read B m 7 (peek (lit 30)) b :=
    .peek (.lit (by decide) (by omega)) (by decide) base
  have u : ruralDivisions_aux_expr.read B m 8 (peek (lit 29)) (m 29) :=
    .peek (.lit (by decide) (by omega)) (by decide) rfl
  cases r with
  | inl A =>
    rw [answer] at result
    obtain ⟨n,run,new,keep⟩ := h.trim low above room start ptr old result.2
    have one := (keep 2 (by decide) (.inl (by omega))).trans h.unit
    refine ⟨n,?_,new,keep⟩
    unfold trimIfCut trimIfTime ruralDivisions_aux_selectTime
    exact ruralDivisions_aux_effect.selectRight h.unit l u result.1.le run one
  | inr F =>
    rw [answer] at result
    refine ⟨m,?_,old,fun _ _ _ ↦ rfl⟩
    unfold trimIfCut trimIfTime ruralDivisions_aux_selectTime
    apply (ruralDivisions_aux_effect.selectLeft h.unit l u result.1 .empty).mono
    omega

private def tested (i : ruralDivisions_aux_instance) (Z : Set (Fin i.u)) (v : Fin i.u)
    (K : Set i.node) :=
  ruralDivisions_aux_trimResult Z (ruralDivisions_aux_solve (i.neighbors true)
    (ruralDivisions_aux_capacity i.graph Z) (v,true) K 4)

/-- Four rounds suffice for the cut threshold three. The test alters
only the work area, flow counters and retained-vertex indicators. -/
private theorem splitInput.testLive
    (h : i.splitInput B b m Z K (fun _ _ ↦ 0) 0)
    (before : m 32+i.u ≤ m 34) (rim : m 33+2*i.u ≤ m 34)
    (v : Fin i.u) (src : m 35 = v.val) (start : b < m 29)
    (space : 4*(2*i.u)+4 ≤ B) :
    ∃ n, ruralDivisions_aux_effect ruralDivisions_aux_instance.testLive B m
      (testLiveTime i.u i.m) n ∧ i.status n (m 32) (i.tested Z v K) ∧
      ∀ j, (j < 23 ∨ 29 < j) → (j < b ∨ i.past b ≤ j) →
        (j < m 34 ∨ m 34+i.cells ≤ j) → (j < m 32 ∨ m 32+i.u ≤ j) → n j = m j := by
  obtain ⟨w,run,same,result⟩ := h.solve before rim v src start 4 space
  have reg := same.cell h.low h.countBase
  have data : i.tables B w :=
    h.data.change (fun j hj ↦ reg _ (by omega) (by unfold limit at *; omega))
  have stat : i.status w (m 32) Z := by
    intro x
    have above := h.statusBase
    have low := h.low
    have lo : 49 ≤ i.past b := by unfold limit at low; unfold past marks; omega
    exact (same _ (.inr (by omega)) (.inr (by omega)) (.inl (by omega))).trans (h.status x)
  obtain ⟨n,trim,bits,keep⟩ := result.trim data h.low h.statusBase h.statusEnd
    ((reg 30 (by decide) (by unfold limit; omega)).trans h.ptr)
    ((reg 31 (by decide) (by unfold limit; omega)).trans h.start)
    (reg 32 (by decide) (by unfold limit; omega)) stat
  refine ⟨n,run.seq trim,bits,?_⟩
  intro j live off count flags
  exact (keep j (by omega) flags).trans (same j live off count)

end ruralDivisions_aux_instance

namespace ruralDivisions_aux_instance

open Function (update)
open ruralDivisions_aux_expr (lit peek)

def terminals (i : ruralDivisions_aux_instance) : Set i.node :=
  (fun w ↦ (w,true)) '' Set.range i.corners

def visit (i : ruralDivisions_aux_instance) (Z : Set (Fin i.u)) (v : Fin i.u) :=
  ruralDivisions_aux_testVertex i.graph (List.finRange i.m).reverse (Set.range i.corners) v Z

private def resetPointer :=
  ruralDivisions_aux_assign (lit 29) (.bin .add (peek (lit 30)) (lit 1))

private def vertexFlag := peek (.bin .add (peek (lit 32)) (peek (lit 35)))

private def visitCode := resetPointer.seq
  (ruralDivisions_aux_select vertexFlag (lit 1) testLive .empty)

private def visitTime (u m : ℕ) := resetPointer.length +
  ruralDivisions_aux_selectTime vertexFlag (lit 1) (testLiveTime u m)

private def visitedFixed (i : ruralDivisions_aux_instance) (b a p : ℕ) (m n : ℕ → ℕ) :=
  ∀ j, (j < 23 ∨ 29 < j) → (j < b ∨ i.past b ≤ j) →
    (j < p ∨ p+i.cells ≤ j) → (j < a ∨ a+i.u ≤ j) → n j = m j

variable {i : ruralDivisions_aux_instance} {b B : ℕ}
    {m : ℕ → ℕ} {Z : Set (Fin i.u)}

/-- Implement the single-vertex test of Graph Minors XIII (8.3).
A vertex already discarded by an earlier cut is skipped. -/
private theorem splitInput.visit
    (h : i.splitInput B b m Z i.terminals (fun _ _ ↦ 0) 0)
    (before : m 32+i.u ≤ m 34) (rim : m 33+2*i.u ≤ m 34)
    (v : Fin i.u) (src : m 35 = v.val) (space : 4*(2*i.u)+4 ≤ B) :
    ∃ n, ruralDivisions_aux_effect visitCode B m (visitTime i.u i.m) n ∧
      i.status n (m 32) (i.visit Z v) ∧ i.visitedFixed b (m 32) (m 34) m n := by
  have low := h.low
  have lo : 49 ≤ b := by unfold limit at low; omega
  have base : b+1 ≤ i.past b := by unfold past marks; omega
  let w := update m 29 (b+1)
  have reg (j) (hj : j ≠ 29) : w j = m j := Function.update_of_ne hj _ _
  have current := h.keep (n := w) (fun j live _ ↦ reg j (by omega))
  have one := current.data.unit
  have roomB := h.high
  have init : ruralDivisions_aux_effect resetPointer B m resetPointer.length w :=
    .assign h.data.unit (.lit (by decide) (by omega))
      (.plus (.peek (.lit (by decide) (by omega)) (by decide) h.ptr)
        (.lit (by decide) (by omega)) (base.trans h.high))
  have src' := (reg _ (by decide)).trans src
  have above := current.statusBase
  have room := current.statusEnd
  have flag : ruralDivisions_aux_expr.read B w 7 vertexFlag (if v ∈ Z then 0 else 1) :=
    .peek (.plus (.peek (.lit (by decide) (by omega)) (by decide) rfl)
      (.peek (.lit (by decide) (by omega)) (by decide) src') (by omega))
      (.inr (by omega)) (current.status v)
  have unit : ruralDivisions_aux_expr.read B w 8 (lit 1) 1 := .lit (by decide) (by omega)
  have eq32 := reg 32 (by decide)
  have eq33 := reg 33 (by decide)
  have eq34 := reg 34 (by decide)
  unfold ruralDivisions_aux_instance.visit ruralDivisions_aux_testVertex
  by_cases keep : v ∈ Z
  · rw [if_pos keep] at flag ⊢
    obtain ⟨n,run,flags,hold⟩ := current.testLive (by rw [eq32,eq34]; exact before)
      (by rw [eq33,eq34]; exact rim) v src' (by simp [w]) space
    rw [eq32] at flags
    unfold tested at flags
    rw [splitNeighbors] at flags
    rw [eq32,eq34] at hold
    refine ⟨n,init.seq ?_,flags,fun j live off count bits ↦
      (hold j live off count bits).trans (reg j (by omega))⟩
    unfold ruralDivisions_aux_selectTime
    apply (ruralDivisions_aux_effect.selectLeft one flag unit (by decide) run).mono
    omega
  rw [if_neg keep] at flag ⊢
  refine ⟨w,init.seq ?_,by rw [← eq32]; exact current.status,fun j live _ _ _ ↦ reg j (by omega)⟩
  unfold ruralDivisions_aux_selectTime
  apply (ruralDivisions_aux_effect.selectRight one flag unit le_rfl .empty one).mono
  omega

end ruralDivisions_aux_instance

namespace ruralDivisions_aux_instance

open Function (update)
open ruralDivisions_aux_expr (lit peek)
open ruralDivisions_aux_fragment (seq)
local infixl:65 " +ᵣ " => ruralDivisions_aux_expr.bin ruralDivisions_aux_alu.add
local infixl:70 " *ᵣ " => ruralDivisions_aux_expr.bin ruralDivisions_aux_alu.mul

private def moveCounts :=
  let n := lit 2 *ᵣ peek (lit 4)
  ruralDivisions_aux_assign (lit 34) (peek (lit 34) +ᵣ n *ᵣ n)

def nextSource := seq moveCounts (ruralDivisions_aux_incr 35)

private def scanStep := seq visitCode nextSource

private def coreScan := ruralDivisions_aux_whileLT 35 4 scanStep

private def scanTime (u m : ℕ) :=
  ruralDivisions_aux_selectTime (peek (lit 35)) (peek (lit 4))
    (u*((visitTime u m + nextSource.length)+1))

def coreAt (i : ruralDivisions_aux_instance) (k : ℕ) :=
  ((List.finRange i.u).take k).foldl i.visit Set.univ

private theorem coreAt.step (i : ruralDivisions_aux_instance) (k : ℕ) (hk : k < i.u) :
    i.coreAt (k+1) = i.visit (i.coreAt k) ⟨k,hk⟩ := by
  unfold coreAt
  rw [List.take_succ_eq_append_getElem (by simpa using hk),List.foldl_append]
  simp

def flags (i : ruralDivisions_aux_instance) := i.past i.limit

def rim (i : ruralDivisions_aux_instance) := i.flags+i.u

def counts (i : ruralDivisions_aux_instance) (k : ℕ) := i.rim+2*i.u+k*i.cells

theorem countStep (i : ruralDivisions_aux_instance) (k : ℕ) :
    i.counts (k+1) = i.counts k + i.cells := by
  rw [counts,counts,Nat.succ_mul k,← Nat.add_assoc]

theorem countMono (i : ruralDivisions_aux_instance) {j k : ℕ} (le : j ≤ k) :
    i.counts j ≤ i.counts k := Nat.add_le_add_left (Nat.mul_le_mul_right _ le) _

/-- At vertex k only the first k flow arrays may have been written.
The next source can start with zero flow without a quadratic clearing pass. -/
structure scanning (i : ruralDivisions_aux_instance) (B k : ℕ) (m : ℕ → ℕ) : Prop where
  data : i.tables B m
  stackBase : m 30 = i.limit
  markBase : m 31 = i.marks i.limit
  retainedBase : m 32 = i.flags
  rimBase : m 33 = i.rim
  flowBase : m 34 = i.counts k
  current : m 35 = k
  retained : i.status m i.flags (i.coreAt k)
  targets : ∀ x : i.node, m (i.rim+i.rank x) = if x ∈ i.terminals then 1 else 0
  free : ∀ j, i.counts k ≤ j → m j = 0
  room : i.counts i.u ≤ B

variable {i : ruralDivisions_aux_instance} {B k : ℕ} {m : ℕ → ℕ}

theorem flagsLow (i : ruralDivisions_aux_instance) : i.limit+8*i.u+4 ≤ i.flags := by
  unfold flags past marks
  omega

theorem rimLow (i : ruralDivisions_aux_instance) (k : ℕ) :
    i.rim+2*i.u ≤ i.counts k := Nat.le_add_right ..

theorem tables.nextSource (h : i.tables B m) (pos : m 35 = k)
    (base : m 34 = i.counts k) (room : i.counts (k+1) ≤ B) (hk : k < i.u) :
    ∃ n, ruralDivisions_aux_effect ruralDivisions_aux_instance.nextSource B m
        ruralDivisions_aux_instance.nextSource.length n ∧ n 35 = k+1 ∧
      n 34 = i.counts (k+1) ∧ ∀ j, j ≠ 34 → j ≠ 35 → n j = m j := by
  have bd := h.room
  unfold limit at bd
  rw [countStep] at room
  let v := update m 34 (i.counts k+i.cells)
  have t : i.tables B v := h.write (.inl (by decide)) _
  have size (s : ℕ) (hs : s ≤ 12) :
      ruralDivisions_aux_expr.read B m s (lit 2 *ᵣ peek (lit 4)) (2*i.u) :=
    .times (.lit (by omega) (by omega))
      (.peek (.lit (by omega) (by omega)) (by decide) h.vertices) (by omega)
  have move : ruralDivisions_aux_effect moveCounts B m moveCounts.length v :=
    .assign h.unit (.lit (by decide) (by omega))
      (.plus (.peek (.lit (by decide) (by omega)) (by decide) base)
        (.times (size 9 (by decide)) (size 10 (by decide))
          (show i.cells ≤ B by omega)) room)
  have inc := ruralDivisions_aux_effect.incr (B := B) (a := 35)
    t.unit (by decide) (by omega) (show v 35 = k by simp [v,pos]) (by omega)
  exact ⟨_,move.seq inc,Function.update_self ..,by simp [v,countStep],
    fun j a b ↦ (Function.update_of_ne b _ v).trans (Function.update_of_ne a _ m)⟩

end ruralDivisions_aux_instance

namespace ruralDivisions_aux_instance

variable {i : ruralDivisions_aux_instance} {B k : ℕ} {m : ℕ → ℕ}

private theorem scanning.ready (h : i.scanning B k m) (hk : k < i.u) :
    i.splitInput B i.limit m (i.coreAt k) i.terminals (fun _ _ ↦ 0) 0 := by
  have high := (i.countMono (Nat.succ_le_of_lt hk)).trans h.room
  rw [countStep] at high
  have bottom := i.flagsLow
  have mid := i.rimLow k
  have eq : i.rim = i.flags+i.u := rfl
  have room : i.past i.limit ≤ B := show i.flags ≤ B by omega
  refine ⟨h.data,le_rfl,room,h.stackBase,h.markBase,?_,?_,?_,?_,?_,?_,?_,?_,?_,by omega⟩
  · rw [h.retainedBase]; exact le_rfl
  · rw [h.retainedBase]; omega
  · rw [h.retainedBase]; exact h.retained
  · rw [h.rimBase]; exact Nat.le_add_right ..
  · rw [h.rimBase]; omega
  · rw [h.rimBase]; exact h.targets
  · rw [h.flowBase]; change i.flags ≤ i.counts k; omega
  · rw [h.flowBase]; exact high
  rw [h.flowBase]
  exact tally.zero i (fun j hj _ ↦ h.free j hj)

private theorem scanning.advance (h : i.scanning B k m) (hk : k < i.u) :
    ∃ n, ruralDivisions_aux_effect scanStep B m
      (visitTime i.u i.m + nextSource.length) n ∧ i.scanning B (k+1) n := by
  have high := (i.countMono (Nat.succ_le_of_lt hk)).trans h.room
  have bottom := i.flagsLow
  have mid := i.rimLow k
  have eq : i.rim = i.flags+i.u := rfl
  have lo : 49 ≤ i.limit := by unfold limit; omega
  have region : i.past i.limit = i.flags := rfl
  have endFlow := i.countStep k
  have flagsRoom : i.flags ≤ B := (h.ready hk).high
  obtain ⟨w,run,bits,hold⟩ := (h.ready hk).visit
    (by rw [h.retainedBase,h.flowBase]; omega) (by rw [h.rimBase,h.flowBase]; exact mid)
    ⟨k,hk⟩ h.current (by omega)
  rw [h.retainedBase,h.flowBase] at hold
  rw [h.retainedBase,← coreAt.step] at bits
  have reg (j) (live : j < 23 ∨ 29 < j) (le : j < i.limit) : w j = m j :=
    hold j live (.inl le) (.inl (by omega)) (.inl (by omega))
  have data : i.tables B w := h.data.change (fun j hj ↦ reg j (by omega) (by omega))
  obtain ⟨n,move,current,base,same⟩ := data.nextSource
    ((reg 35 (by decide) (by omega)).trans h.current)
    ((reg 34 (by decide) (by omega)).trans h.flowBase) high hk
  have keep (j) (live : 29 < j) (endJ : j < 34) : n j = m j :=
    (same j (by omega) (by omega)).trans (reg j (.inr live) (by omega))
  refine ⟨n,run.seq move,data.change (fun j hj ↦ same j (by omega) (by omega)),
    (keep _ (by decide) (by decide)).trans h.stackBase,
    (keep _ (by decide) (by decide)).trans h.markBase,
    (keep _ (by decide) (by decide)).trans h.retainedBase,
    (keep _ (by decide) (by decide)).trans h.rimBase,base,current,?_,?_,?_,h.room⟩
  · intro x
    exact (same _ (by omega) (by omega)).trans (bits x)
  · intro x
    have := i.rankBound x
    rw [same _ (by omega) (by omega),hold _ (.inr (by omega)) (.inr (by omega))
      (.inl (by omega)) (.inr (by omega)),h.targets]
  intro j hj
  rw [same _ (by omega) (by omega),hold _ (.inr (by omega)) (.inr (by omega))
    (.inr (by omega)) (.inr (by omega)),h.free _ (by omega)]

private theorem scanning.finish (h : i.scanning B 0 m) :
    ∃ n, ruralDivisions_aux_effect coreScan B m (scanTime i.u i.m) n ∧ i.scanning B i.u n := by
  have low := h.data.room
  unfold limit at low
  apply ruralDivisions_aux_effect.whileLT (I := i.scanning B)
    (x := 35) (y := 4) (by decide) (by decide) (by omega) (by omega)
    h.data.unit i.u h
  · intro j _ w state
    rw [state.current,state.data.vertices]
  exact fun j hj _ state ↦ state.advance hj

theorem coreAt.final (i : ruralDivisions_aux_instance) :
    i.coreAt i.u = (List.finRange i.u).foldl i.visit Set.univ := by
  simp [coreAt,List.take_of_length_le]

/-- The linked lists visit the edges in reverse input order. The scan
and the torso argument are valid for this order as well. -/
theorem coreAt.properties (i : ruralDivisions_aux_instance) :
    let Z := i.coreAt i.u
    Set.range i.corners ⊆ Z ∧ Small i.graph.tail i.graph.head Set.univ Set.univ Z ∧
    Four Prod.fst Prod.snd (roads i.graph.tail i.graph.head Set.univ Set.univ Z) Z
      (Set.range i.corners) ∧
    (ruralDivisions_aux_cross i.graph i.corners ↔
      ∃ X Y, ruralDivisions_aux_reduced i.graph i.corners Z X Y) := by
  obtain ⟨step,ok,eq⟩ := ruralDivisions_aux_runScan i.graph (Set.range i.corners)
    (edges := (List.finRange i.m).reverse) (by simp) (List.finRange i.u)
  rw [coreAt.final]
  unfold visit
  rw [eq]
  obtain ⟨keep,small,four⟩ := ruralDivisions_aux_scan i.graph (Set.range i.corners) step ok
    (List.finRange i.u) (by simp)
  exact ⟨keep,small,four,ruralDivisions_aux_twoPathsIff keep small⟩

end ruralDivisions_aux_instance

namespace ruralDivisions_aux_instance

open Function (update)
open ruralDivisions_aux_expr (lit peek)
open ruralDivisions_aux_fragment (seq)
local infixl:65 " +ᵣ " => ruralDivisions_aux_expr.bin ruralDivisions_aux_alu.add
local infixl:70 " *ᵣ " => ruralDivisions_aux_expr.bin ruralDivisions_aux_alu.mul

private def workStart := lit 49 +ᵣ lit 7 *ᵣ peek (lit 6) +ᵣ lit 2 *ᵣ peek (lit 4)

private def firstMark := workStart +ᵣ lit 6 *ᵣ (lit 2 *ᵣ peek (lit 4) +ᵣ lit 2)

def firstFlag := firstMark +ᵣ lit 2 *ᵣ peek (lit 4)

def firstRim := firstFlag +ᵣ peek (lit 4)

def firstCount := firstRim +ᵣ lit 2 *ᵣ peek (lit 4)

private def pointerCode :=
  seq (ruralDivisions_aux_assign (lit 30) workStart)
    (seq (ruralDivisions_aux_assign (lit 31) firstMark)
      (seq (ruralDivisions_aux_assign (lit 32) firstFlag)
        (seq (ruralDivisions_aux_assign (lit 33) firstRim)
          (seq (ruralDivisions_aux_assign (lit 34) firstCount)
            (ruralDivisions_aux_assign (lit 35) (lit 0))))))

private def rimSlot (j : Fin 4) :=
  peek (lit 33) +ᵣ (lit 2 *ᵣ peek (lit 42 +ᵣ lit 5 *ᵣ peek (lit 6) +ᵣ lit (2*j.val)) +ᵣ lit 1)

private def setRim (j : Fin 4) := ruralDivisions_aux_assign (rimSlot j) (lit 1)

variable {i : ruralDivisions_aux_instance} {B : ℕ} {m : ℕ → ℕ}

private theorem tables.readStart (h : i.tables B m) :
    ruralDivisions_aux_expr.read B m 8 workStart i.limit := by
  have le := h.room
  unfold limit at le ⊢
  exact .plus (.plus (.lit (by decide) (by omega)) (.times (.lit (by decide) (by omega))
    (.peek (.lit (by decide) (by omega)) (by decide) h.edges) (by omega)) (by omega))
    (.times (.lit (by decide) (by omega))
      (.peek (.lit (by decide) (by omega)) (by decide) h.vertices) (by omega)) le

private theorem tables.readMarks (h : i.tables B m) (room : i.counts i.u ≤ B) :
    ruralDivisions_aux_expr.read B m 8 firstMark (i.marks i.limit) := by
  have high := (i.rimLow i.u).trans room
  unfold rim flags past marks at high
  have bd := h.room
  unfold limit at bd
  exact .plus h.readStart
    (.times (.lit (by decide) (by omega)) (.plus
      (.times (.lit (by decide) (by omega))
        (.peek (.lit (by decide) (by omega)) (by decide) h.vertices) (by omega))
      (.lit (by decide) (by omega)) (by omega)) (by omega)) (by omega)

theorem tables.readFlags (h : i.tables B m) (room : i.counts i.u ≤ B) :
    ruralDivisions_aux_expr.read B m 8 firstFlag i.flags := by
  have high := (i.rimLow i.u).trans room
  unfold rim flags past at high
  have bd := h.room
  unfold limit at bd
  exact .plus (h.readMarks room) (.times (.lit (by decide) (by omega))
    (.peek (.lit (by decide) (by omega)) (by decide) h.vertices) (by omega)) (by omega)

theorem tables.readRim (h : i.tables B m) (room : i.counts i.u ≤ B) :
    ruralDivisions_aux_expr.read B m 8 firstRim i.rim := by
  have high := (i.rimLow i.u).trans room
  unfold rim at high
  have bd := h.room
  unfold limit at bd
  exact .plus (h.readFlags room)
    (.peek (.lit (by decide) (by omega)) (by decide) h.vertices) (by omega)

theorem tables.readCounts (h : i.tables B m) (room : i.counts i.u ≤ B) :
    ruralDivisions_aux_expr.read B m 8 firstCount (i.counts 0) := by
  have high := (i.rimLow i.u).trans room
  have bd := h.room
  unfold limit at bd
  rw [counts,Nat.zero_mul,Nat.add_zero]
  exact .plus (h.readRim room) (.times (.lit (by decide) (by omega))
    (.peek (.lit (by decide) (by omega)) (by decide) h.vertices) (by omega)) high

end ruralDivisions_aux_instance

namespace ruralDivisions_aux_instance

open Function (update)
open ruralDivisions_aux_expr (lit peek)

structure pointers (i : ruralDivisions_aux_instance) (B : ℕ) (m : ℕ → ℕ) : Prop where
  data : i.tables B m
  stackBase : m 30 = i.limit
  markBase : m 31 = i.marks i.limit
  retainedBase : m 32 = i.flags
  rimBase : m 33 = i.rim
  flowBase : m 34 = i.counts 0
  current : m 35 = 0
  room : i.counts i.u ≤ B

variable {i : ruralDivisions_aux_instance} {B : ℕ} {m : ℕ → ℕ}

theorem tables.pointersHeld (h : i.tables B m) (room : i.counts i.u ≤ B) :
    ∃ n, ruralDivisions_aux_effect pointerCode B m pointerCode.length n ∧
      i.pointers B n ∧ ∀ j, 36 ≤ j → n j = m j := by
  let p := update m 30 i.limit
  let q := update p 31 (i.marks i.limit)
  let r := update q 32 i.flags
  let s := update r 33 i.rim
  let t := update s 34 (i.counts 0)
  let n := update t 35 0
  have hp : i.tables B p := h.write (.inl (by decide)) _
  have hq : i.tables B q := hp.write (.inl (by decide)) _
  have hr : i.tables B r := hq.write (.inl (by decide)) _
  have hs : i.tables B s := hr.write (.inl (by decide)) _
  have ht : i.tables B t := hs.write (.inl (by decide)) _
  have hn : i.tables B n := ht.write (.inl (by decide)) _
  have bd := h.room
  unfold limit at bd
  have e₁ := ruralDivisions_aux_effect.assign h.unit (.lit (by decide) (show 30 ≤ B by omega))
    h.readStart
  have e₂ := ruralDivisions_aux_effect.assign hp.unit (.lit (by decide) (show 31 ≤ B by omega))
    (hp.readMarks room)
  have e₃ := ruralDivisions_aux_effect.assign hq.unit (.lit (by decide) (show 32 ≤ B by omega))
    (hq.readFlags room)
  have e₄ := ruralDivisions_aux_effect.assign hr.unit (.lit (by decide) (show 33 ≤ B by omega))
    (hr.readRim room)
  have e₅ := ruralDivisions_aux_effect.assign hs.unit (.lit (by decide) (show 34 ≤ B by omega))
    (hs.readCounts room)
  have e₆ := ruralDivisions_aux_effect.assign ht.unit (.lit (by decide) (show 35 ≤ B by omega))
    (.lit (by decide) (Nat.zero_le _))
  refine ⟨n,e₁.seq (e₂.seq (e₃.seq (e₄.seq (e₅.seq e₆)))),⟨hn,?_,?_,?_,?_,?_,?_,room⟩,?_⟩
  · simp [n,t,s,r,q,p]
  · simp [n,t,s,r,q]
  · simp [n,t,s,r]
  · simp [n,t,s]
  · simp [n,t]
  · simp [n]
  intro j hj
  simp [n,t,s,r,q,p,Function.update_of_ne,show j ≠ 30 by omega,show j ≠ 31 by omega,
    show j ≠ 32 by omega,show j ≠ 33 by omega,show j ≠ 34 by omega,show j ≠ 35 by omega]

private theorem tables.pointers (h : i.tables B m) (room : i.counts i.u ≤ B) :
    ∃ n, ruralDivisions_aux_effect pointerCode B m pointerCode.length n ∧
      i.pointers B n ∧ ∀ j, i.limit ≤ j → n j = m j := by
  obtain ⟨v,run,ptr,save⟩ := h.pointersHeld room
  exact ⟨v,run,ptr,fun j hj ↦ save j (by unfold limit at hj; omega)⟩

def rimNode (i : ruralDivisions_aux_instance) (j : Fin 4) : i.node := (i.corners j,true)

private theorem pointers.setRim (h : i.pointers B m) (j : Fin 4) :
    let a := i.rim+i.rank (i.rimNode j)
    let n := update m a 1
    ruralDivisions_aux_effect (ruralDivisions_aux_instance.setRim j) B m
      (ruralDivisions_aux_instance.setRim j).length n ∧ i.pointers B n := by
  intro a n
  have lo : 49 ≤ i.limit := by unfold limit; omega
  have low := i.flagsLow
  have eq : i.rim = i.flags+i.u := rfl
  have size := i.rankBound (i.rimNode j)
  have size' := size
  unfold rank at size'
  have high := (i.rimLow i.u).trans h.room
  have above : i.limit ≤ a := by unfold a; omega
  have bd := h.data.room
  have offset : 42+5*i.m+2*j.val ≤ B := by unfold limit at bd; omega
  have term : ruralDivisions_aux_expr.read B m 9
      (.peek (.bin .add (.bin .add (.lit 42) (.bin .mul (.lit 5) (.peek (.lit 6)))) (.lit (2*j.val))))
      (i.corners j).val :=
    .peek (.plus (.plus (.lit (by decide) (by omega))
      (.times (.lit (by decide) (by omega))
        (.peek (.lit (by decide) (by omega)) (by decide) h.data.edges) (by omega)) (by omega))
      (.lit (by decide) (by omega)) offset) (.inr (by omega)) (h.data.term j)
  have addr : ruralDivisions_aux_expr.read B m 7 (rimSlot j) a :=
    .plus (.peek (.lit (by decide) (by omega)) (by decide) h.rimBase)
      (.plus (.times (.lit (by decide) (by omega)) term (by omega))
        (.lit (by decide) (by omega)) (by omega)) (by omega)
  have reg (k : ℕ) (hk : k < 39) : n k = m k := Function.update_of_ne (by omega) _ _
  exact ⟨.assign h.data.unit addr (.lit (by decide) (by omega)),h.data.write (.inr above) _,
    (reg _ (by decide)).trans h.stackBase,(reg _ (by decide)).trans h.markBase,
    (reg _ (by decide)).trans h.retainedBase,(reg _ (by decide)).trans h.rimBase,
    (reg _ (by decide)).trans h.flowBase,(reg _ (by decide)).trans h.current,h.room⟩

end ruralDivisions_aux_instance

namespace ruralDivisions_aux_instance

open Function (update)

private def markRim : List (Fin 4) → ruralDivisions_aux_fragment
  | [] => .empty
  | j::l => (setRim j).seq (markRim l)

def initializeCore := pointerCode.seq (markRim (List.finRange 4))

variable {i : ruralDivisions_aux_instance} {B : ℕ} {m : ℕ → ℕ}

theorem pointers.markRim (h : i.pointers B m) (l : List (Fin 4)) :
    ∃ n, ruralDivisions_aux_effect (ruralDivisions_aux_instance.markRim l) B m
      (ruralDivisions_aux_instance.markRim l).length n ∧ i.pointers B n ∧
      ∀ a, n a = if ∃ j ∈ l, a = i.rim+i.rank (i.rimNode j) then 1 else m a := by
  induction l generalizing m with
  | nil => exact ⟨_,.empty,h,by simp⟩
  | cons j l ih =>
    obtain ⟨run,next⟩ := h.setRim j
    obtain ⟨n,rest,done,eq⟩ := ih next
    refine ⟨n,run.seq rest,done,?_⟩
    intro a
    rw [eq]
    by_cases t : ∃ k ∈ l, a = i.rim+i.rank (i.rimNode k)
    · obtain ⟨k,hk,hit⟩ := t
      rw [if_pos ⟨k,hk,hit⟩,if_pos ⟨k,List.mem_cons_of_mem _ hk,hit⟩]
    rw [if_neg t]
    by_cases hit : a = i.rim+i.rank (i.rimNode j)
    · rw [if_pos ⟨j,List.mem_cons_self,hit⟩,hit,Function.update_self]
    have miss : ¬∃ k ∈ j::l, a = i.rim+i.rank (i.rimNode k) := by
      rintro ⟨k,hk,heq⟩
      rcases List.mem_cons.mp hk with same|mem
      · exact hit (same ▸ heq)
      exact t ⟨k,mem,heq⟩
    rw [if_neg miss,Function.update_of_ne hit]

private theorem indexed.initCore (h : i.indexed B m) (room : i.counts i.u ≤ B) :
    ∃ n, ruralDivisions_aux_effect initializeCore B m initializeCore.length n ∧
      i.scanning B 0 n := by
  have low := i.flagsLow
  have high := i.rimLow i.u
  have eq : i.rim = i.flags+i.u := rfl
  have data := h.tables (by omega)
  obtain ⟨v,init,ptr,keep⟩ := data.pointers room
  obtain ⟨n,run,t,entry⟩ := ptr.markRim (List.finRange 4)
  have val (a : ℕ) (ha : i.limit ≤ a) :
      n a = if ∃ j : Fin 4, a = i.rim+i.rank (i.rimNode j) then 1 else 0 := by
    rw [entry,keep _ ha,h.free _ ha]
    simp
  refine ⟨n,init.seq run,t.data,t.stackBase,t.markBase,t.retainedBase,t.rimBase,
    t.flowBase,t.current,?_,?_,?_,room⟩
  · intro x
    have miss : ¬ ∃ j, i.flags+x.val = i.rim+i.rank (i.rimNode j) := by
      rintro ⟨j,e⟩
      omega
    rw [val _ (by omega),if_neg miss]
    exact (if_pos (show x ∈ i.coreAt 0 from Set.mem_univ _)).symm
  · intro x
    have hit : (∃ j, i.rim+i.rank x = i.rim+i.rank (i.rimNode j)) ↔ x ∈ i.terminals := by
      constructor
      · rintro ⟨j,he⟩
        exact ⟨_,⟨j,rfl⟩,(i.rankInj (Nat.add_left_cancel he)).symm⟩
      rintro ⟨_,⟨j,rfl⟩,rfl⟩
      exact ⟨j,rfl⟩
    rw [val _ (by omega)]
    simp only [hit]
  intro a ha
  have before := i.rimLow 0
  have miss : ¬ ∃ j, a = i.rim+i.rank (i.rimNode j) := by
    rintro ⟨j,e⟩
    have := i.rankBound (i.rimNode j)
    omega
  rw [val _ (by omega),if_neg miss]

def buildCore := initializeCore.seq coreScan

private theorem indexed.buildCore (h : i.indexed B m) (room : i.counts i.u ≤ B) :
    ∃ n, ruralDivisions_aux_effect ruralDivisions_aux_instance.buildCore B m
      (initializeCore.length + scanTime i.u i.m) n ∧ i.scanning B i.u n := by
  obtain ⟨w,init,start⟩ := h.initCore room
  obtain ⟨n,run,done⟩ := start.finish
  exact ⟨n,init.seq run,done⟩

end ruralDivisions_aux_instance

namespace ruralDivisions_aux_instance

/-- The flow storage has one pair of split-vertex indices per ordered
pair and one block per source. All addresses fit in a fixed polynomial. -/
theorem countBound (i : ruralDivisions_aux_instance) :
    i.counts i.u ≤ (i.u+i.m+2)^9 := by
  let n := i.u+i.m+2
  have le : 2 ≤ n := by unfold n; omega
  have nc : n ≤ n^3 := by simpa using Nat.pow_le_pow_right (by omega : 0 < n) (show 1 ≤ 3 by decide)
  have cubes := Nat.pow_le_pow_left (show i.u ≤ n by unfold n; omega) 3
  have eq : i.counts i.u = 61+7*i.m+19*i.u+4*i.u^3 := by
    unfold counts rim flags past marks limit cells
    ring
  rw [eq]
  calc
    _ ≤ 64*n^3 := by unfold n at *; omega
    _ ≤ n^6*n^3 := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left le 6)
    _ = n^9 := by rw [← pow_add]

private theorem visitBound (u m : ℕ) :
    visitTime u m ≤ visitTime 1 1 * (m+u+1) := by
  let n := m+u+1
  have c (k : ℕ) : k ≤ k*n := Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
  have v : u ≤ 1*n := by unfold n; omega
  have e : u+m ≤ (1+1)*n := by unfold n; omega
  have add {x y a b : ℕ} (l : x ≤ a*n) (r : y ≤ b*n) : x+y ≤ (a+b)*n := by
    rw [Nat.add_mul]; exact Nat.add_le_add l r
  have left (k : ℕ) {x a : ℕ} (l : x ≤ a*n) : k*x ≤ k*a*n := by
    rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left k l
  have right (k : ℕ) {x a : ℕ} (l : x ≤ a*n) : x*k ≤ a*k*n := by
    rw [Nat.mul_right_comm a k n]; exact Nat.mul_le_mul_right k l
  have sel (x y : ruralDivisions_aux_expr) {p q : ℕ} (l : p ≤ q*n) :
      ruralDivisions_aux_selectTime x y p ≤ ruralDivisions_aux_selectTime x y q * n :=
    add (c _) (add (c _) (add l (c _)))
  have reset : clearTime u ≤ clearTime 1*n :=
    add (c _) (sel _ _ (right _ (left 2 v)))
  have search : searchTime true gates u m ≤ searchTime true gates 1 1*n :=
    add (c _) (right _ (add (left 4 e) (c _)))
  have replay : replayTime u ≤ replayTime 1*n :=
    add (c _) (sel _ _ (right _ (left 2 v)))
  have attempt : tryTime u m ≤ tryTime 1 1*n :=
    sel _ _ (add (add reset (c _)) (add search replay))
  have trim : trimIfTime u ≤ trimIfTime 1*n :=
    sel _ _ (add (c _) (sel _ _ (right _ v)))
  exact add (c _) (sel _ _ (add (left 4 attempt) trim))

private theorem scanBound (u m : ℕ) :
    initializeCore.length + scanTime u m ≤
      (initializeCore.length + scanTime 1 1) * (u+1) * (m+u+1) := by
  let n := m+u+1
  let a := visitTime 1 1 + nextSource.length + 1
  have le : visitTime u m + nextSource.length + 1 ≤ a*n := by
    have extra := Nat.le_mul_of_pos_right (nextSource.length+1) (show 0 < n by unfold n; omega)
    have visit : visitTime u m ≤ visitTime 1 1*n := visitBound u m
    unfold a
    rw [Nat.add_assoc (visitTime 1 1),Nat.add_mul]
    omega
  have steps := Nat.mul_le_mul_left u le
  rw [← Nat.mul_assoc,Nat.mul_comm u a] at steps
  have c (k : ℕ) : k ≤ k*(u+1)*n :=
    (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)).trans
      (Nat.le_mul_of_pos_right _ (show 0 < n by unfold n; omega))
  have add {x y a b : ℕ} (l : x ≤ a*(u+1)*n) (r : y ≤ b*(u+1)*n) :
      x+y ≤ (a+b)*(u+1)*n := by
    rw [Nat.add_mul a b (u+1),Nat.add_mul]; exact Nat.add_le_add l r
  have work : u*(visitTime u m+nextSource.length+1) ≤ 1*a*(u+1)*n := by
    rw [one_mul]
    exact steps.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left a (Nat.le_succ _)))
  exact add (c _) (add (c _) (add (c _) (add work (c _))))

end ruralDivisions_aux_instance

namespace ruralDivisions_aux_instance

variable {i : ruralDivisions_aux_instance} {B k : ℕ} {m n : ℕ → ℕ}

private theorem scanning.agree (h : i.scanning B k m)
    (same : ruralDivisions_aux_agree 7 m n) : i.scanning B k n := by
  have low := i.flagsLow
  have base : 49 ≤ i.limit := by unfold limit; omega
  have eq : i.rim = i.flags+i.u := rfl
  have mid := i.rimLow k
  have reg (j) (hj : 23 ≤ j) : n j = m j := (same j (.inr hj)).symm
  refine ⟨h.data.change (fun j hj ↦ (same j (by omega)).symm),
    (reg 30 (by decide)).trans h.stackBase,(reg 31 (by decide)).trans h.markBase,
    (reg 32 (by decide)).trans h.retainedBase,(reg 33 (by decide)).trans h.rimBase,
    (reg 34 (by decide)).trans h.flowBase,(reg 35 (by decide)).trans h.current,
    ?_,?_,?_,h.room⟩
  · exact fun x ↦ (reg (i.flags+x.val) (by omega)).trans (h.retained x)
  · exact fun x ↦ (reg (i.rim+i.rank x) (by omega)).trans (h.targets x)
  exact fun j hj ↦ (reg j (by omega)).trans (h.free j hj)

def coreCost := initializeCore.length + scanTime 1 1

theorem indexed.runCore (h : i.indexed B m) (space : (i.u+i.m+2)^9 ≤ B) :
    ∃ n, ruralDivisions_aux_runs ruralDivisions_aux_instance.buildCore B m (coreCost*(i.u+1)*(i.m+i.u+1)) n ∧
      (∀ j, n j ≤ B) ∧ i.scanning B i.u n := by
  obtain ⟨v,init,done⟩ := h.buildCore (i.countBound.trans space)
  obtain ⟨n,run,bound,eq⟩ := init m h.bound (fun _ _ ↦ rfl)
  exact ⟨n,run.mono (scanBound i.u i.m),bound,done.agree eq⟩

end ruralDivisions_aux_instance

namespace ruralDivisions_aux_instance

def crossAnswer (i : ruralDivisions_aux_instance) (find : Bool) (out : Value) : Prop :=
  if find = true ∧ ruralDivisions_aux_cross i.graph i.corners then
    ∃ P Q : Path i.graph, P.between (i.corners 0) (i.corners 2) ∧
      Q.between (i.corners 1) (i.corners 3) ∧ Disjoint (Set.range P.v) (Set.range Q.v) ∧
      out = .pair (ruralDivisions_aux_pathCode P) (ruralDivisions_aux_pathCode Q)
  else out = .bit (decide (ruralDivisions_aux_cross i.graph i.corners))

def pathResult (i : ruralDivisions_aux_instance) (find : Bool) (n : ℕ → ℕ) :=
  ∃ out dst, i.crossAnswer find out ∧ GraphRAM.Layout out dst ∧
    n 0 = dst.length ∧ ∀ j : Fin dst.length, n (j.val+1) = dst.get j

private theorem crossAnswer.shape {i : ruralDivisions_aux_instance} {find : Bool}
    {out : Value} {l : List ℕ} (ok : i.crossAnswer find out) (layout : GraphRAM.Layout out l) :
    ∃ t r, l = t :: r ∧
      (t = 3 → ruralDivisions_aux_isPair ruralDivisions_aux_packet ruralDivisions_aux_packet out) ∧
      (t ≠ 3 → out = .bit (decide (t = 1))) := by
  unfold crossAnswer at ok
  split at ok
  · obtain ⟨P,Q,_,_,_,rfl⟩ := ok
    have packet (R : Path i.graph) : ruralDivisions_aux_packet (ruralDivisions_aux_pathCode R) :=
      ⟨_,_,rfl,⟨_,_,rfl,fun _ ↦ ⟨_,rfl⟩⟩,⟨_,_,rfl,fun _ ↦ ⟨_,rfl⟩⟩⟩
    cases layout
    exact ⟨3,_,rfl,fun _ ↦ ⟨_,_,rfl,packet P,packet Q⟩,fun h ↦ (h rfl).elim⟩
  subst out
  cases layout
  generalize decide (ruralDivisions_aux_cross i.graph i.corners) = flag
  cases flag
  · exact ⟨0,[],rfl,fun h ↦ (by cases h),fun _ ↦ rfl⟩
  exact ⟨1,[],rfl,fun h ↦ (by cases h),fun _ ↦ rfl⟩

end ruralDivisions_aux_instance

section

open GroupSFM.Machine (Small)

variable {G : ruralDivisions_aux_env ruralDivisions_aux_instance}
    {out : ruralDivisions_aux_instance → Value} {find : Bool}

private theorem ruralDivisions_aux_P.pathOutput
    (one : ruralDivisions_aux_P G (fun _ ↦ .idx 1))
    (ok : ∀ i : ruralDivisions_aux_instance, i.crossAnswer find (out i))
    (data : ruralDivisions_aux_encoded G out) : ruralDivisions_aux_P G out := by
  obtain ⟨l,layout,tape⟩ := data
  choose t r eq yes no using fun i ↦ (ok i).shape (layout i)
  have tag := (one.readFirst (n := t) (l := r)
    (tape.congr fun i ↦ congrArg ruralDivisions_aux_tape (eq i))).1
  apply ruralDivisions_aux_P.branch (P := fun i ↦ t i = 3) (tag.eqIdx (one.nat 3))
  · intro W k
    exact ruralDivisions_aux_parse.decode
      (ruralDivisions_aux_parse.pair ruralDivisions_aux_packetParser ruralDivisions_aux_packetParser)
      (one.pull k) (fun i ↦ yes i.1 i.2) (fun i ↦ layout i.1) (tape.pull k)
  intro W k
  exact ((tag.eqIdx one).pull k).congr (fun i ↦ (no i.val i.property).symm)

private theorem ruralDivisions_aux_runPaths {code : List GraphRAM.Instruction} {a b : ℕ}
    (ram : ∀ i : ruralDivisions_aux_instance, GraphRAM.Exec code
      (a * (i.u+1) * (i.m+i.u+1)) ((i.u+i.m+2)^b) i.input (out i))
    (ok : ∀ i : ruralDivisions_aux_instance, i.crossAnswer find (out i)) :
    ∃ q d e, ∀ i : ruralDivisions_aux_instance, graphRun q code a d e i.u i.m i.input
      (i.crossAnswer find) := by
  have words : Time (fun i : ruralDivisions_aux_instance ↦ i.u+i.m) (fun i ↦ i.input.words) := by
    apply (((Small.base.add (.const 2)).pow 2).mul (.const 10)).mono
    intro i
    have h := i.words
    simp only [start,Value.words] at h
    omega
  have compile : ∀ W : ruralDivisions_aux_env ruralDivisions_aux_instance,
      ruralDivisions_aux_P W (fun _ ↦ .idx 1) →
      ruralDivisions_aux_P W ruralDivisions_aux_instance.input → ruralDivisions_aux_P W out := by
    intro W one data
    have src := one.societyInput data
    unfold ruralDivisions_aux_instance.input ruralDivisions_aux_input graphCode at data
    have u := data.fst.fst
    have m := data.fst.snd.len
    have clock := ((one.nat a).mul (u.add one)).mul ((m.add u).add one)
    have space := one.power ((u.add m).add (one.nat 2)) b
    exact one.pathOutput ok (one.simulate clock space (fun _ ↦ src.spec) code ram)
  obtain ⟨q,d,e,run⟩ := ruralDivisions_aux_launchRAM words ram compile
  refine ⟨q,d,e,fun i ↦ ?_⟩
  obtain ⟨t,x,exec,calls,time,bits,ops,cpu,rfl⟩ := run i
  exact ⟨t,_,exec,calls,time,bits,ops,cpu,ok i⟩

end

def ruralDivisions_aux_scannedPaths (find : Bool) : Prop :=
  ∃ (body : ruralDivisions_aux_fragment) (a b : ℕ), ∀ (i : ruralDivisions_aux_instance)
    (B : ℕ), (i.u+i.m+2)^b ≤ B → ∀ m, (∀ j, m j ≤ B) → i.scanning B i.u m → ∃ n,
      ruralDivisions_aux_runs body B m (a * (i.u+1) * (i.m+i.u+1)) n ∧
      i.pathResult find n

/-- Start a four-terminal test or search from the raw input. The graph,
the two adjacency lists, and the retained set are shared by both modes. -/
theorem ruralDivisions_aux_launchPaths {find : Bool}
    (program : ruralDivisions_aux_scannedPaths find) :
    ∃ (q : Program) (code : List GraphRAM.Instruction) (a d e : ℕ),
      ∀ i : ruralDivisions_aux_instance, graphRun q code a d e i.u i.m i.input
        (i.crossAnswer find) := by
  obtain ⟨body,a,b,h⟩ := program
  let d := ruralDivisions_aux_passCost false 1 + ruralDivisions_aux_passCost true 1
  let c := ruralDivisions_aux_instance.coreCost
  let prep := ruralDivisions_aux_room.seq ruralDivisions_aux_passBoth
  let code := ((prep.seq ruralDivisions_aux_instance.buildCore).seq body).place 0
  let time := 64+d+c+a
  have exec (i : ruralDivisions_aux_instance) :
      ∃ out, GraphRAM.Exec code (time*(i.u+1)*(i.m+i.u+1)) ((i.u+i.m+2)^max 9 b) i.input out ∧
        i.crossAnswer find out := by
    let B := (i.u+i.m+2)^max 9 b
    have cap (k) (le : k ≤ max 9 b) : (i.u+i.m+2)^k ≤ B :=
      Nat.pow_le_pow_right (by omega) le
    have lower : (i.u+i.m+2)*64 ≤ B := by
      apply le_trans _ (cap 7 (by omega))
      rw [show 7 = 6+1 from rfl,pow_succ,Nat.mul_comm]
      exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (show 2 ≤ i.u+i.m+2 by omega) 6)
    have u : i.u ≤ B := by omega
    have room : 5*i.m+48 ≤ B := by omega
    obtain ⟨m,first,ready⟩ := i.loadRun u room
    obtain ⟨w,lists,arrays⟩ := i.passRun (by omega) ready
    obtain ⟨v,core,bound,scan⟩ := arrays.runCore (cap 9 (le_max_left _ _))
    obtain ⟨n,search,out,dst,ok,layout,len,data⟩ := h i B (cap b (le_max_right _ _)) v bound scan
    have cost₁ : 30*i.m+64 ≤ 64*(i.u+1)*(i.m+i.u+1) := by nlinarith
    have cost₂ : ruralDivisions_aux_passCost false i.m + ruralDivisions_aux_passCost true i.m ≤
        d*(i.u+1)*(i.m+i.u+1) := by
      apply (Nat.add_le_add (ruralDivisions_aux_passTime false i.m)
        (ruralDivisions_aux_passTime true i.m)).trans
      rw [← Nat.add_mul]
      exact Nat.mul_le_mul (Nat.le_mul_of_pos_right d (Nat.succ_pos _)) (by omega)
    refine ⟨out,?_,ok⟩
    apply ruralDivisions_aux_runs.exec (a := (prep.seq ruralDivisions_aux_instance.buildCore).seq body)
      (m := i.initialMemory) (n := n) _ i.layout layout (fun _ ↦ rfl) (i.smallInput u room) len data
    apply (((first.seq lists).seq core).seq search).mono
    change _ ≤ (64+d+c+a)*(i.u+1)*(i.m+i.u+1)
    rw [Nat.add_mul,Nat.add_mul,Nat.add_mul,Nat.add_mul,Nat.add_mul,Nat.add_mul]
    exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add cost₁ cost₂) le_rfl) le_rfl
  choose out ram ok using exec
  obtain ⟨q,d',e,run⟩ := ruralDivisions_aux_runPaths (out := out) ram ok
  exact ⟨q,code,time,d',e,run⟩

theorem ruralDivisions_aux_graphWiden {u m a b d e d' e' : ℕ} {q : Program}
    {code : List GraphRAM.Instruction} {x : Value} {P Q : Value → Prop}
    (h : graphRun q code a d e u m x P)
    (lt : a ≤ b) (ld : d ≤ d') (le : e ≤ e') (post : ∀ y, P y → Q y) :
    graphRun q code b d' e' u m x Q := by
  obtain ⟨t,y,run,calls,work,bits,⟨p,ops,hp⟩,ram,ok⟩ := h
  have bigger := Nat.pow_le_pow_right (show 0 < u+m+2 by omega) ld
  refine ⟨t,y,run,calls,work.trans bigger,bits.trans (Nat.pow_le_pow_right (by omega) le),
    ⟨p,ops,hp.trans bigger⟩,?_,post _ ok⟩
  obtain ⟨src,dst,j,pc,mem,ins,outs,cost,rest⟩ := ruralDivisions_aux_larger ram bigger
  exact ⟨src,dst,j,pc,mem,ins,outs,
    cost.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ lt)),rest⟩

namespace ruralDivisions_aux_instance

/- Each retained vertex supplies a row of the torso in (8.3) and
a column of the edge labels in (8.6). The source is marked before
the search. Subsequent visits may only enter discarded vertices. -/
def travel (i : ruralDivisions_aux_instance) (Z : Set (Fin i.u)) (x y : i.node) : ℤ :=
  if y.1 ∉ Z ∧ y ∈ i.neighbors false x then 1 else 0

def sweep (i : ruralDivisions_aux_instance) (Z : Set (Fin i.u)) (z : Fin i.u) :=
  {v : Fin i.u | (v,false) ∈ ruralDivisions_aux_reach (i.neighbors false) (i.travel Z) (z,false)}

variable {i : ruralDivisions_aux_instance} {Z T : Set (Fin i.u)} {z : Fin i.u}

private theorem incidentIff (i : ruralDivisions_aux_instance) (x y : Fin i.u) :
    y ∈ i.incident x ↔ x = y ∨ Adj i.graph.tail i.graph.head Set.univ x y := by
  rw [rowOrder,ruralDivisions_aux_neighbors]
  constructor
  · intro h
    rcases List.mem_cons.mp h with eq|mem
    · exact .inl eq.symm
    right
    rcases List.mem_append.mp mem with l|r
    · obtain ⟨e,he,eq⟩ := List.mem_map.mp l
      exact ⟨e,trivial,.inl ⟨by simpa using (List.mem_filter.mp he).2,eq⟩⟩
    obtain ⟨e,he,eq⟩ := List.mem_map.mp r
    exact ⟨e,trivial,.inr ⟨eq,by simpa using (List.mem_filter.mp he).2⟩⟩
  rintro (rfl|⟨e,_,⟨l,r⟩|⟨l,r⟩⟩)
  · exact List.mem_cons_self
  · exact List.mem_cons_of_mem _ (List.mem_append_left _
      (List.mem_map.mpr ⟨e,List.mem_filter.mpr ⟨by simp,by simpa using l⟩,r⟩))
  exact List.mem_cons_of_mem _ (List.mem_append_right _
    (List.mem_map.mpr ⟨e,List.mem_filter.mpr ⟨by simp,by simpa using r⟩,l⟩))

theorem sweepRegion (r : Region i.graph.tail i.graph.head Set.univ Set.univ (Z \ {z}) T)
    (hz : z ∈ T) : i.sweep Z z = T := by
  have nn (x y) : 0 ≤ i.travel Z x y := by unfold travel; split <;> decide
  have live (x y) (h : 0 < i.travel Z x y) : y.1 ∉ Z ∧ y ∈ i.neighbors false x := by
    unfold travel at h
    split at h
    · assumption
    exact (lt_irrefl _ h).elim
  obtain ⟨start,closed,least⟩ := ruralDivisions_aux_reachSpec nn
    (fun x y h ↦ (live x y h).2) (z,false)
  have sub := least {p : i.node | p.1 ∈ T} hz (by
    intro x hx y e
    obtain ⟨out,mem⟩ := live x y e
    obtain ⟨w,hw,eq⟩ := List.mem_map.mp mem
    have h : w = y.1 := congrArg Prod.fst eq
    rw [h] at hw
    rcases (i.incidentIff _ _).mp hw with eq|adj
    · change y.1 ∈ T
      rw [← eq]
      exact hx
    exact r.full _ hx y.1 ⟨trivial,fun a ↦ out a.1⟩ adj)
  refine Set.Subset.antisymm (fun v hv ↦ @sub (v,false) hv) ?_
  apply r.tied.closed (i.sweep Z z) hz start
  intro v _ hv w hw e
  by_cases eq : w = z
  · subst w; exact start
  have out : w ∉ Z := fun h ↦ (r.inside hw).2 ⟨h,eq⟩
  have edge : (w,false) ∈ i.neighbors false (v,false) :=
    List.mem_map.mpr ⟨w,(i.incidentIff v w).mpr (.inr e),rfl⟩
  exact closed _ hv _ (by simp [travel,out,edge])

theorem sweepInside (i : ruralDivisions_aux_instance) (Z : Set (Fin i.u)) (z : Fin i.u) :
    Region i.graph.tail i.graph.head Set.univ Set.univ (Z \ {z}) (i.sweep Z z) ∧
      z ∈ i.sweep Z z := by
  obtain ⟨T,r,hz⟩ := ruralDivisions_aux_regionAt
    (show z ∈ Set.univ \ (Z \ {z}) from ⟨trivial,fun h ↦ h.2 rfl⟩)
    i.graph.tail i.graph.head Set.univ
  rw [sweepRegion r hz]
  exact ⟨r,hz⟩

private theorem sweepTouches (hz : z ∈ Z)
    (r : Region i.graph.tail i.graph.head Set.univ Set.univ Z T)
    {v : Fin i.u} (hv : v ∈ T) :
    v ∈ i.sweep Z z ↔ z ∈ fringe i.graph.tail i.graph.head Set.univ Z T := by
  obtain ⟨s,start⟩ := i.sweepInside Z z
  constructor
  · intro seen
    refine ⟨hz,?_⟩
    by_contra no
    have all : i.sweep Z z ⊆ T := s.tied.closed T seen hv (by
      intro x _ hx y hy e
      refine r.full x hx y ⟨trivial,fun mem ↦ ?_⟩ e
      have eq : y = z := Classical.byContradiction fun ne ↦ (s.inside hy).2 ⟨mem,ne⟩
      subst y
      exact no ⟨x,hx,e⟩)
    exact (r.inside (all start)).2 hz
  rintro ⟨_,x,hx,adj⟩
  have off {y} (hy : y ∈ T) : y ∈ Set.univ \ (Z \ {z}) :=
    ⟨trivial,fun a ↦ (r.inside hy).2 a.1⟩
  exact r.tied.closed (i.sweep Z z) hx (s.full _ start _ (off hx) adj.flip)
    (fun u _ hu w hw ↦ s.full u hu w (off hw)) hv

/-- A label contains the seed precisely when one of the edge's ends
has been reached. This also covers loops and edges inside the core. -/
theorem sweepLabel {t : Fin i.m → Set (Fin i.u)}
    (col : ruralDivisions_aux_Coloring i.graph.tail i.graph.head Set.univ Set.univ Z t)
    (hz : z ∈ Z) (e : Fin i.m) :
    z ∈ t e ↔ i.graph.tail e ∈ i.sweep Z z ∨ i.graph.head e ∈ i.sweep Z z := by
  obtain ⟨s,start⟩ := i.sweepInside Z z
  constructor
  · intro h
    rcases col.side (e := e) trivial with ⟨_,_,eq⟩|⟨T,r,side,eq⟩
    · rw [eq] at h
      rcases h with rfl|rfl
      · exact .inl start
      exact .inr start
    rw [eq] at h
    exact side.imp (fun a ↦ (sweepTouches hz r a).mpr h)
      (fun a ↦ (sweepTouches hz r a).mpr h)
  have endSeen (v) (inc : ruralDivisions_aux_meets i.graph.tail i.graph.head e v)
      (seen : v ∈ i.sweep Z z) : z ∈ t e := by
    by_cases same : v = z
    · subst v
      exact col.retained trivial hz inc
    have off : v ∈ Set.univ \ Z := ⟨trivial,fun h ↦ (s.inside seen).2 ⟨h,same⟩⟩
    obtain ⟨T,r,hv⟩ := ruralDivisions_aux_regionAt off i.graph.tail i.graph.head Set.univ
    rw [col.ofOutside trivial inc r hv]
    exact (sweepTouches hz r hv).mp seen
  exact fun side ↦ side.elim (endSeen _ (.inl rfl)) (endSeen _ (.inr rfl))

end ruralDivisions_aux_instance
end
end Disk
end GroupOptimization.DeltaModularIP
end
