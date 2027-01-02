import GroupOptimization.DeltaModularIP.PlaneTopologyAndFlatWalls.Definitions.ForEach
import GraphMinor.Compute.Basic
import GraphMinor.Compute.Graph

noncomputable section

namespace GroupOptimization.DeltaModularIP

open Module
open scoped Classical

namespace Disk

open Function (Bijective Injective Involutive Surjective comp_apply)
open GroupSFM.Machine hiding Small
open PlaneWall (Sphere)
open Interface (Operations)

namespace ruralDivisions_aux_instance

open Function (update)
open ruralDivisions_aux_expr (lit peek)
open ruralDivisions_aux_fragment (seq)

variable {a B p k j r s : ℕ} {m n : ℕ → ℕ} {v : Fin k → ℕ} {edges : Bool}

variable {i : ruralDivisions_aux_instance} {P Q : Path i.graph}

open Shared Shared.WallGraph Shared.Torso

variable {x y t : Fin i.u} {e : Fin i.m} {A : Set (Fin i.u)}

local infixl:65 " +ᵣ " => ruralDivisions_aux_expr.bin ruralDivisions_aux_alu.add
local infixl:65 " -ᵣ " => ruralDivisions_aux_expr.bin ruralDivisions_aux_alu.sub
local infixl:70 " *ᵣ " => ruralDivisions_aux_expr.bin ruralDivisions_aux_alu.mul

/-- A sweep considers both directions of each edge. The mask at q permits
only the chosen side of the torso and vertices removed by the third reduction. -/
private structure sweepData (i : ruralDivisions_aux_instance) (B r p q : ℕ)
    (A : Set (Fin i.u)) (m : ℕ → ℕ) : Prop where
  data : i.tables B m
  reg : 30 ≤ r ∧ r ≤ 34
  low : i.limit ≤ q
  mid : q+i.u ≤ p
  high : p+3*i.u ≤ B
  ptr : m r = p
  mask : m (r+3) = q
  allowed : ∀ x : Fin i.u, m (q+x.val) = if x ∈ A then 1 else 0

private def nodeSlot (r : ℕ) (b : Bool) := peek (lit r) +ᵣ lit 3 *ᵣ endpointExpr b

private def nodeDepth (r : ℕ) (b : Bool) := peek (nodeSlot r b +ᵣ lit 2)

private def linkTest (r : ℕ) (b : Bool) :=
  (lit 1 -ᵣ nodeDepth r b) *ᵣ peek (peek (lit (r+3)) +ᵣ endpointExpr b) *ᵣ nodeDepth r (!b)

private def saveLink (r : ℕ) (b : Bool) :=
  seq (seq (ruralDivisions_aux_assign (nodeSlot r b) (endpointExpr (!b)))
    (ruralDivisions_aux_assign (nodeSlot r b +ᵣ lit 1) (peek (lit 23))))
    (ruralDivisions_aux_assign (nodeSlot r b +ᵣ lit 2) (nodeDepth r (!b) +ᵣ lit 1))

private def relax (r : ℕ) (b : Bool) :=
  ruralDivisions_aux_select (lit 0) (linkTest r b) (saveLink r b) .empty

private def relaxBoth (r : ℕ) := seq (relax r false) (relax r true)

variable {q : ℕ}

private theorem sweepData.keep (h : i.sweepData B r p q A m)
    (fixed : ∀ j, j < p → j ≠ 23 → j ≠ 24 → n j = m j) : i.sweepData B r p q A n := by
  have := h.low
  have := h.mid
  have := h.reg
  have low : 49 ≤ i.limit := by unfold limit; omega
  exact ⟨h.data.change (fun j hj ↦ fixed j (by omega) (by omega) (by omega)),h.reg,h.low,h.mid,h.high,
    (fixed _ (by omega) (by omega) (by omega)).trans h.ptr,
    (fixed _ (by omega) (by omega) (by omega)).trans h.mask,
    fun x ↦ (fixed _ (by omega) (by omega) (by omega)).trans (h.allowed x)⟩

private theorem sweepData.write (h : i.sweepData B r p q A m) (j : ℕ) (le : p ≤ j) (z : ℕ) :
    i.sweepData B r p q A (update m j z) :=
  h.keep (fun _ _ _ _ ↦ Function.update_of_ne (by omega) _ _)

private theorem sweepData.slot (h : i.sweepData B r p q A m)
    (b : Bool) (hs : s ≤ 17) (idx : m 23 = e.val) :
    ruralDivisions_aux_expr.read B m s (nodeSlot r b) (p+3*(i.endpoint b e).val) := by
  have := h.reg
  have := h.high
  have := h.data.room
  have := (i.endpoint b e).isLt
  have low : 49 ≤ i.limit := by unfold limit; omega
  exact .plus (.peek (.lit (by omega) (by omega)) (by omega) h.ptr)
    (.times (.lit (by omega) (by omega)) (h.data.endpointExpr b (by omega) idx) (by omega)) (by omega)

private theorem sweepData.readDepth (h : i.sweepData B r p q A m)
    (b : Bool) (hs : s ≤ 17) (idx : m 23 = e.val) :
    ruralDivisions_aux_expr.read B m s (nodeDepth r b) (depth (i := i) m p (i.endpoint b e)) := by
  have := h.high
  have := h.low
  have := h.mid
  have := (i.endpoint b e).isLt
  have low : 49 ≤ i.limit := by unfold limit; omega
  exact .peek (.plus (h.slot b hs idx) (.lit (by omega) (by omega)) (by omega)) (by omega) rfl

private theorem sweepData.test (h : i.sweepData B r p q A m)
    (f : i.forest p A t m) (b : Bool) (idx : m 23 = e.val) :
    ∃ z, ruralDivisions_aux_expr.read B m 8 (linkTest r b) z ∧
      (0 < z ↔ depth (i := i) m p (i.endpoint b e) = 0 ∧
        i.endpoint b e ∈ A ∧ 0 < depth (i := i) m p (i.endpoint (!b) e)) := by
  have := h.reg
  have := h.low
  have := h.mid
  have := h.high
  have := (i.endpoint b e).isLt
  have low : 49 ≤ i.limit := by unfold limit; omega
  let x := i.endpoint b e
  let y := i.endpoint (!b) e
  have bit : ruralDivisions_aux_expr.read B m 9 (peek (peek (lit (r+3)) +ᵣ endpointExpr b))
      (if x ∈ A then 1 else 0) :=
    .peek (.plus (.peek (.lit (by decide) (by omega)) (by omega) h.mask)
      (h.data.endpointExpr b (by decide) idx) (by omega)) (by omega) (h.allowed x)
  have le : (1-depth (i := i) m p x)*(if x ∈ A then 1 else 0) ≤ 1 := by split <;> simp
  have cap := Nat.mul_le_mul_right (depth (i := i) m p y) le
  rw [one_mul] at cap
  have upper := cap.trans ((f.limit y).trans (by omega : i.u ≤ B))
  refine ⟨_,.times (.times (.minus (.lit (by decide) (show 1 ≤ B by omega))
    (h.readDepth b (by decide) idx) (by omega)) bit (le.trans (by omega)))
    (h.readDepth (!b) (by decide) idx) upper,?_⟩
  by_cases hx : i.endpoint b e ∈ A
  · by_cases eq : depth (i := i) m p (i.endpoint b e) = 0
    · simp [x,hx,eq]
    simp [x,hx,eq,show 1-depth (i := i) m p (i.endpoint b e) = 0 by omega]
  simp [x,hx]

private theorem sweepData.save (h : i.sweepData B r p q A m)
    (f : i.forest p A t m) (b : Bool) (idx : m 23 = e.val)
    (new : depth (i := i) m p (i.endpoint b e) = 0)
    (allowed : i.endpoint b e ∈ A) (old : 0 < depth (i := i) m p (i.endpoint (!b) e)) :
    ∃ n, ruralDivisions_aux_effect (saveLink r b) B m (saveLink r b).length n ∧
      (∀ j, j < p ∨ p+3*i.u ≤ j → n j = m j) ∧ i.forest p A t n ∧
      (∀ x : Fin i.u, 0 < depth (i := i) m p x → 0 < depth (i := i) n p x) ∧
      0 < depth (i := i) n p (i.endpoint b e) := by
  let x := i.endpoint b e
  let y := i.endpoint (!b) e
  let a := p+3*x.val
  have floor : 49 ≤ i.limit := by unfold limit; omega
  have := h.low
  have := h.mid
  have := h.high
  have apos : p ≤ a := Nat.le_add_right ..
  have endA : a+3 ≤ p+3*i.u := by unfold a; omega
  have link : i.graph.joins e x y := by
    cases b
    · exact .inl ⟨rfl,rfl⟩
    exact .inr ⟨rfl,rfl⟩
  let v := update m a y.val
  let w := update v (a+1) e.val
  let d := depth (i := i) m p y
  let n := update w (a+2) (d+1)
  have keep : ∀ j, j < a ∨ a+3 ≤ j → n j = m j := by
    intro j hj
    simp [n,w,v,show j ≠ a by omega,show j ≠ a+1 by omega,show j ≠ a+2 by omega]
  have hv : i.sweepData B r p q A v := h.write _ apos _
  have hw : i.sweepData B r p q A w := hv.write _ (by omega) _
  have ev : v 23 = e.val := (Function.update_of_ne (by omega) _ _).trans idx
  have ew : w 23 = e.val := (Function.update_of_ne (by omega) _ _).trans ev
  have same : depth (i := i) w p y = d := by
    have ne : x ≠ y := by
      intro eq
      change 0 < depth (i := i) m p y at old
      rw [← eq] at old
      exact old.ne' new
    unfold d depth w v a
    rw [Function.update_of_ne (by omega),Function.update_of_ne (by omega)]
  have ptr := ruralDivisions_aux_effect.assign h.data.unit (h.slot b (by decide) idx)
    (h.data.endpointExpr (!b) (by decide) idx)
  have label := ruralDivisions_aux_effect.assign hv.data.unit
    (.plus (hv.slot b (by decide) ev) (.lit (by decide) (show 1 ≤ B by omega)) (by change a+1 ≤ B; omega))
    (.peek (.lit (by decide) (by omega)) (by decide) ev)
  have dist := hw.readDepth (!b) (s := 8) (by decide) ew
  rw [show depth (i := i) w p (i.endpoint (!b) e) = d from same] at dist
  have le : d ≤ i.u := f.limit y
  have mark := ruralDivisions_aux_effect.assign hw.data.unit
    (.plus (hw.slot b (by decide) ew) (.lit (by decide) (show 2 ≤ B by omega)) (by change a+2 ≤ B; omega))
    (.plus dist (.lit (by decide) (show 1 ≤ B by omega)) (by omega))
  have dn : depth (i := i) n p x = d+1 := Function.update_self ..
  refine ⟨n,(ptr.seq label).seq mark,fun j hj ↦ keep j (by omega),
    f.extend allowed new old link keep ?_ ?_ dn,?_,by rw [show i.endpoint b e = x from rfl,dn]; omega⟩
  · change n a = y.val
    simp [n,w,v]
  · change n (a+1) = e.val
    simp [n,w]
  intro z hz
  by_cases eq : z = x
  · exact eq.symm ▸ (show 0 < depth (i := i) n p x by rw [dn]; omega)
  unfold depth
  rw [keep _ (by unfold a; omega)]
  exact hz

private def reached (i : ruralDivisions_aux_instance) (p : ℕ) (m : ℕ → ℕ) :=
  {x : Fin i.u | 0 < depth (i := i) m p x}

private def carryEdge (i : ruralDivisions_aux_instance) (p : ℕ) (A : Set (Fin i.u))
    (m n : ℕ → ℕ) (e : Fin i.m) (b : Bool) :=
  i.endpoint (!b) e ∈ i.reached p m → i.endpoint b e ∈ A → i.endpoint b e ∈ i.reached p n

private theorem sweepData.relaxOne (h : i.sweepData B r p q A m)
    (f : i.forest p A t m) (b : Bool) (idx : m 23 = e.val) :
    ∃ n, ruralDivisions_aux_effect (relax r b) B m (relax r b).length n ∧
      (∀ j, j < p ∨ p+3*i.u ≤ j → n j = m j) ∧ i.forest p A t n ∧
      i.reached p m ⊆ i.reached p n ∧ i.carryEdge p A m n e b := by
  obtain ⟨z,read,test⟩ := h.test f b idx
  by_cases pass : 0 < z
  · obtain ⟨new,allowed,old⟩ := test.mp pass
    obtain ⟨n,run,keep,ok,sub,hit⟩ := h.save f b idx new allowed old
    exact ⟨n,.left h.data.unit (.lit (by decide) (Nat.zero_le _)) read pass run,keep,ok,
      fun x hx ↦ sub x hx,fun _ _ ↦ hit⟩
  refine ⟨m,.right h.data.unit (.lit (by decide) (Nat.zero_le _)) read (le_of_not_gt pass)
    .empty h.data.unit,fun _ _ ↦ rfl,f,Set.Subset.rfl,?_⟩
  intro old allowed
  exact Nat.pos_of_ne_zero fun eq ↦ pass (test.mpr ⟨eq,allowed,old⟩)

private theorem sweepData.floor (h : i.sweepData B r p q A m) : 49 ≤ p := by
  have := h.low
  have := h.mid
  unfold limit at *
  omega

private theorem sweepData.relaxEdge (h : i.sweepData B r p q A m)
    (f : i.forest p A t m) (idx : m 23 = e.val) :
    ∃ n, ruralDivisions_aux_effect (relaxBoth r) B m (relaxBoth r).length n ∧
      (∀ j, j < p ∨ p+3*i.u ≤ j → n j = m j) ∧ i.forest p A t n ∧
      i.reached p m ⊆ i.reached p n ∧ ∀ b, i.carryEdge p A m n e b := by
  obtain ⟨v,left,kv,fv,sv,go⟩ := h.relaxOne f false idx
  have hv := h.keep (n := v) (fun j hj _ _ ↦ kv j (.inl hj))
  have := h.floor
  obtain ⟨w,right,kw,fw,sw,back⟩ := hv.relaxOne fv true
    ((kv 23 (.inl (by omega))).trans idx)
  refine ⟨w,left.seq right,fun j hj ↦ (kw j hj).trans (kv j hj),fw,sv.trans sw,?_⟩
  rintro (_|_) old allowed
  · exact sw (go old allowed)
  exact back (sv old) allowed

private def edgeSweep (r : ℕ) := ruralDivisions_aux_forEach 6 (relaxBoth r)

private def sweepCharge (r k : ℕ) := ruralDivisions_aux_forCost 6 k (relaxBoth r).length

private def swept (i : ruralDivisions_aux_instance) (p : ℕ) (m n : ℕ → ℕ) :=
  ∀ j, j ≠ 23 → j < p ∨ p+3*i.u ≤ j → n j = m j

private theorem sweepData.passEdges (h : i.sweepData B r p q A m) (f : i.forest p A t m) :
    ∃ n, ruralDivisions_aux_effect (edgeSweep r) B m (sweepCharge r i.m) n ∧
      i.swept p m n ∧ i.forest p A t n ∧ i.reached p m ⊆ i.reached p n ∧
      ∀ e b, i.carryEdge p A m n e b := by
  have := h.floor
  have := h.high
  have limitB := h.data.room
  unfold limit at limitB
  let I (k : ℕ) (w : ℕ → ℕ) := i.swept p m w ∧ i.forest p A t w ∧
    i.reached p m ⊆ i.reached p w ∧ ∀ e : Fin i.m, e.val < k → ∀ b, i.carryEdge p A m w e b
  have start : I 0 m := ⟨fun _ _ _ ↦ rfl,f,Set.Subset.rfl,fun _ he ↦ (Nat.not_lt_zero _ he).elim⟩
  have fixed {k v} (g : I k v) : i.sweepData B r p q A v :=
    h.keep (fun j hj ne _ ↦ g.1 j ne (.inl hj))
  have index {k v} (g : I k v) (z) : I k (update v 23 z) := by
    have same : i.reached p (update v 23 z) = i.reached p v := by
      ext x
      change 0 < update v 23 z (p+3*x.val+2) ↔ 0 < v (p+3*x.val+2)
      rw [Function.update_of_ne (by omega)]
    refine ⟨fun j ne hj ↦ (Function.update_of_ne ne _ _).trans (g.1 j ne hj),
      g.2.1.keep (fun _ _ _ ↦ Function.update_of_ne (by omega) _ _),
      same.symm ▸ g.2.2.1,?_⟩
    intro e he b old allowed
    rw [same]
    exact g.2.2.2 e he b old allowed
  have step (e : Fin i.m) v (g : I e.val v) (idx : v 23 = e.val) :
      ∃ w, ruralDivisions_aux_effect (relaxBoth r) B v (relaxBoth r).length w ∧ w 23 = e.val ∧
        I (e.val+1) w := by
    obtain ⟨w,run,keep,ok,sub,go⟩ := (fixed g).relaxEdge g.2.1 idx
    refine ⟨w,run,(keep 23 (.inl (by omega))).trans idx,fun j ne hj ↦
      (keep j hj).trans (g.1 j ne hj),ok,g.2.2.1.trans sub,?_⟩
    intro a ha b old allowed
    rcases (Nat.lt_succ_iff.mp ha).eq_or_lt with eq|lt
    · obtain rfl : a = e := Fin.ext eq
      exact go b (g.2.2.1 old) allowed
    exact sub (g.2.2.2 a lt b old allowed)
  obtain ⟨n,run,same,ok,sub,go⟩ := ruralDivisions_aux_effect.forEach I (by omega)
    (r := 6) (by decide) (by omega) start
    (fun g ↦ ⟨(fixed g).data.unit,(fixed g).data.edges⟩) index step
  exact ⟨n,run,same,ok,sub,fun e ↦ go e e.isLt⟩

private theorem passAlong (go : ∀ e b, i.carryEdge p A m n e b)
    (edge : i.graph.joins e x y) (old : x ∈ i.reached p m) (allowed : y ∈ A) :
    y ∈ i.reached p n := by
  rcases edge with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact go e true old allowed
  exact go e false old allowed

private def flood (r : ℕ) :=
  seq (ruralDivisions_aux_assign (lit 24) (lit 0))
    (ruralDivisions_aux_whileLT 24 4 (seq (edgeSweep r) (ruralDivisions_aux_incr 24)))

private def floodTime (r u m : ℕ) :=
  (ruralDivisions_aux_assign (lit 24) (lit 0)).length +
    ruralDivisions_aux_selectTime (peek (lit 24)) (peek (lit 4))
      (u*(sweepCharge r m + (ruralDivisions_aux_incr 24).length + 1))

private def flowFixed (i : ruralDivisions_aux_instance) (p : ℕ) (m n : ℕ → ℕ) :=
  ∀ j, j ≠ 23 → j ≠ 24 → j < p ∨ p+3*i.u ≤ j → n j = m j

private theorem sweepData.flood (h : i.sweepData B r p q A m) (f : i.forest p A t m)
    (path : P.between t x) (sub : Set.range P.v ⊆ A) (root : t ∈ i.reached p m) :
    ∃ n, ruralDivisions_aux_effect (ruralDivisions_aux_instance.flood r) B m (floodTime r i.u i.m) n ∧
      i.flowFixed p m n ∧ i.forest p A t n ∧ x ∈ i.reached p n := by
  have := h.floor
  have := h.high
  have len : P.len+1 ≤ i.u := by simpa using Fintype.card_le_of_injective P.v P.v.injective
  let I (k : ℕ) (v : ℕ → ℕ) :=
    i.flowFixed p m v ∧ i.forest p A t v ∧ v 24 = k ∧
    ∀ j : Fin (P.len+1), j.val ≤ k → P.v j ∈ i.reached p v
  have data {k v} (g : I k v) : i.sweepData B r p q A v :=
    h.keep (fun j hj a b ↦ g.1 j a b (.inl hj))
  have same (v : ℕ → ℕ) (z : ℕ) : i.reached p (update v 24 z) = i.reached p v := by
    ext a
    change 0 < update v 24 z (p+3*a.val+2) ↔ 0 < v (p+3*a.val+2)
    rw [Function.update_of_ne (by omega)]
  have init := ruralDivisions_aux_effect.assign (B := B) h.data.unit
    (.lit (by decide) (show 24 ≤ B by omega)) (.lit (by decide) (Nat.zero_le _))
  have start : I 0 (update m 24 0) := by
    refine ⟨fun _ _ ne _ ↦ Function.update_of_ne ne _ _,
      f.keep (fun _ _ _ ↦ Function.update_of_ne (by omega) _ _),Function.update_self ..,?_⟩
    intro j hj
    have zero : j = 0 := Fin.ext (Nat.eq_zero_of_le_zero hj)
    rwa [zero,path.1,same]
  have step (k : ℕ) (hk : k < i.u) (v : ℕ → ℕ) (g : I k v) :
      ∃ w, ruralDivisions_aux_effect (seq (edgeSweep r) (ruralDivisions_aux_incr 24)) B v
        (sweepCharge r i.m+(ruralDivisions_aux_incr 24).length) w ∧ I (k+1) w := by
    obtain ⟨w,run,fixed,ok,mono,go⟩ := (data g).passEdges g.2.1
    have inc := ruralDivisions_aux_effect.incr (a := 24) (B := B)
      ((fixed 2 (by decide) (.inl (by omega))).trans (data g).data.unit) (by decide) (by omega)
      ((fixed 24 (by decide) (.inl (by omega))).trans g.2.2.1) (by omega)
    refine ⟨_,run.seq inc,fun j a b hj ↦ (Function.update_of_ne b _ _).trans
      ((fixed j a hj).trans (g.1 j a b hj)),ok.keep
      (fun _ _ _ ↦ Function.update_of_ne (by omega) _ _),Function.update_self ..,?_⟩
    intro j hj
    rw [same]
    by_cases le : j.val ≤ k
    · exact mono (g.2.2.2 j le)
    let l : Fin P.len := ⟨k,by omega⟩
    have eq : j = l.succ := Fin.ext (by simp [l]; omega)
    rw [eq]
    exact passAlong go (P.step l) (g.2.2.2 _ le_rfl) (sub ⟨_,rfl⟩)
  obtain ⟨n,run,kept,ok,_,all⟩ := ruralDivisions_aux_effect.whileLT (x := 24) (y := 4)
    (by decide) (by decide) (by omega) (by omega) (data start).data.unit i.u start
    (fun _ _ _ g ↦ by rw [g.2.2.1,(data g).data.vertices]) step
  exact ⟨n,init.seq run,kept,ok,path.2 ▸ all (Fin.last _) (by simp; omega)⟩

private theorem floodTime.bound (r u m : ℕ) :
    floodTime r u m ≤ floodTime r 1 1 * (u+1) * (m+u+1) := by
  let n := (u+1)*(m+u+1)
  have pos : 0 < n := by unfold n; positivity
  have add {x y a b : ℕ} (l : x ≤ a*n) (r : y ≤ b*n) : x+y ≤ (a+b)*n := by
    rw [Nat.add_mul]; exact Nat.add_le_add l r
  have c (x) := Nat.le_mul_of_pos_right x pos
  have sweep : sweepCharge r m ≤ sweepCharge r 1 * (m+u+1) :=
    ruralDivisions_aux_forBound (by omega) (by omega)
  have grow : sweepCharge r m + (ruralDivisions_aux_incr 24).length + 1 ≤
      (sweepCharge r 1 + (ruralDivisions_aux_incr 24).length + 1) * (m+u+1) := by
    rw [Nat.add_mul,Nat.add_mul]
    exact Nat.add_le_add (Nat.add_le_add sweep (Nat.le_mul_of_pos_right _ (by omega)))
      (Nat.le_mul_of_pos_right _ (by omega))
  have steps := Nat.mul_le_mul (Nat.le_succ u) grow
  rw [← Nat.mul_assoc,Nat.mul_comm (u+1),Nat.mul_assoc] at steps
  rw [Nat.mul_assoc (floodTime r 1 1)]
  unfold floodTime ruralDivisions_aux_selectTime
  rw [one_mul]
  exact add (c _) (add (c _) (add (c _) (add steps (c _))))

private def plant (r : ℕ) :=
  ruralDivisions_aux_assign (peek (lit r) +ᵣ lit 3 *ᵣ peek (lit (r+2)) +ᵣ lit 2) (lit 1)

private theorem sweepData.plant (h : i.sweepData B r p q A m) (ht : t ∈ A)
    (sink : m (r+2) = t.val) (fresh : ∀ x : Fin i.u, depth (i := i) m p x = 0) :
    ∃ n, ruralDivisions_aux_effect (ruralDivisions_aux_instance.plant r) B m
      (ruralDivisions_aux_instance.plant r).length n ∧ i.flowFixed p m n ∧
      i.forest p A t n ∧ t ∈ i.reached p n := by
  have := h.floor
  have := h.high
  have := h.reg
  have seed := ruralDivisions_aux_effect.assign (B := B) h.data.unit
    (.plus (.plus (.peek (.lit (by decide) (by omega)) (by omega) h.ptr)
      (.times (.lit (by decide) (show 3 ≤ B by omega))
        (.peek (.lit (by decide) (by omega)) (by omega) sink) (by omega)) (by omega))
      (.lit (by decide) (show 2 ≤ B by omega)) (by omega))
    (.lit (by decide) (show 1 ≤ B by omega))
  refine ⟨_,seed,fun j _ _ hj ↦ Function.update_of_ne (by omega) _ _,forest.seed ht ?_,?_⟩
  · intro x
    by_cases eq : x = t
    · subst x
      rw [if_pos rfl]; exact Function.update_self ..
    rw [if_neg eq]
    unfold depth
    rw [Function.update_of_ne (by omega)]
    exact fresh x
  change 0 < update m (p+3*t.val+2) 1 (p+3*t.val+2)
  simp

private def storeLengths (r : ℕ) :=
  seq (ruralDivisions_aux_assign (lit (r+2))
     (peek (peek (lit r) +ᵣ lit 3 *ᵣ peek (lit (r+1)) +ᵣ lit 2)))
    (ruralDivisions_aux_assign (lit (r+3)) (peek (lit (r+2)) -ᵣ lit 1))

private def findLinks (r : ℕ) := seq (seq (plant r) (flood r)) (storeLengths r)

private def linkCost (r : ℕ) := (plant r).length + floodTime r 1 1 + (storeLengths r).length

private def linksFixed (i : ruralDivisions_aux_instance) (r p : ℕ) (m n : ℕ → ℕ) :=
  ∀ j, j ≠ 23 → j ≠ 24 → j ≠ r+2 → j ≠ r+3 → j < p ∨ p+3*i.u ≤ j → n j = m j

private theorem sweepData.store (h : i.sweepData B r p q A m)
    (src : m (r+1) = x.val) (hp : P.between x t) (recP : recorded p m P) :
    ∃ n, ruralDivisions_aux_effect (storeLengths r) B m (storeLengths r).length n ∧
      (∀ j, j ≠ r+2 → j ≠ r+3 → n j = m j) ∧ route (p+3*i.u) r n P := by
  have reg := h.reg
  have := h.floor
  have := h.high
  have le : P.len+1 ≤ i.u := by simpa using Fintype.card_le_of_injective P.v P.v.injective
  let w := update m (r+2) (P.len+1)
  let n := update w (r+3) P.len
  have start : m (p+3*x.val+2) = P.len+1 := recP.start hp
  have left := ruralDivisions_aux_effect.assign (B := B) h.data.unit
    (.lit (by decide) (show r+2 ≤ B by omega))
    (.peek (.plus (.plus (.peek (.lit (by decide) (by omega)) (by omega) h.ptr)
      (.times (.lit (by decide) (show 3 ≤ B by omega))
        (.peek (.lit (by decide) (by omega)) (by omega) src) (by omega)) (by omega))
      (.lit (by decide) (show 2 ≤ B by omega)) (by omega)) (by omega) start)
  have right := ruralDivisions_aux_effect.assign (B := B)
    (show w 2 = 1 from (Function.update_of_ne (by omega) _ _).trans h.data.unit)
    (.lit (by decide) (show r+3 ≤ B by omega))
    (.minus (.peek (.lit (by decide) (by omega)) (by omega) (show w (r+2) = P.len+1 from
      Function.update_self ..)) (.lit (by decide) (show 1 ≤ B by omega)) (by omega))
  have keep : ∀ j, j ≠ r+2 → j ≠ r+3 → n j = m j := by
    intro j l u
    simp [n,w,l,u]
  have base := (keep r (by omega) (by omega)).trans h.ptr
  refine ⟨n,left.seq right,keep,by omega,by omega,?_,?_,Function.update_self ..,?_⟩
  · rw [keep _ (by omega) (by omega),src,hp.1]
  · exact (Function.update_of_ne (by omega) _ _).trans (Function.update_self ..)
  intro j
  rw [base,keep (p+3*(P.v j.castSucc).val) (by omega) (by omega),
    keep (p+3*(P.v j.castSucc).val+1) (by omega) (by omega)]
  exact recP.next j

private theorem sweepData.find (h : i.sweepData B r p q A m)
    (src : m (r+1) = x.val) (sink : m (r+2) = t.val)
    (fresh : ∀ x : Fin i.u, depth (i := i) m p x = 0)
    {S : Set (Fin i.u)} (linked : Tied i.graph.tail i.graph.head Set.univ S)
    (sub : S ⊆ A) (hx : x ∈ S) (ht : t ∈ S) :
    ∃ n, ruralDivisions_aux_effect (findLinks r) B m (linkCost r*(i.u+1)*(i.m+i.u+1)) n ∧
      i.linksFixed r p m n ∧ ∃ P : Path i.graph, P.between x t ∧
        Set.range P.v ⊆ A ∧ route (p+3*i.u) r n P := by
  obtain ⟨Q,path,inside,_⟩ := ruralDivisions_aux_path (G := i.graph) linked ht hx
  obtain ⟨v,seed,fix₁,f,root⟩ := h.plant (sub ht) sink fresh
  have hv := h.keep (n := v) (fun j hj a b ↦ fix₁ j a b (.inl hj))
  obtain ⟨w,scan,fix₂,g,found⟩ := hv.flood f path (inside.trans sub) root
  have hw := hv.keep (n := w) (fun j hj a b ↦ fix₂ j a b (.inl hj))
  obtain ⟨P,hp,allowed,recP⟩ := g x found
  have reg := h.reg
  have := h.floor
  have sw : w (r+1) = x.val := (fix₂ _ (by omega) (by omega) (.inl (by omega))).trans
    ((fix₁ _ (by omega) (by omega) (.inl (by omega))).trans src)
  obtain ⟨n,record,fix₃,ok⟩ := hw.store sw hp recP
  refine ⟨n,((seed.seq scan).seq record).mono ?_,fun j l u a b hj ↦ (fix₃ j a b).trans
    ((fix₂ j l u hj).trans (fix₁ j l u hj)),P,hp,allowed,ok⟩
  have c (a : ℕ) : a ≤ a*(i.u+1)*(i.m+i.u+1) :=
    (Nat.le_mul_of_pos_right _ (by omega : 0 < i.u+1)).trans
      (Nat.le_mul_of_pos_right _ (by omega))
  unfold linkCost
  simp only [Nat.add_mul]
  exact Nat.add_le_add (Nat.add_le_add (c _) (floodTime.bound _ _ _)) (c _)

private def restorePair := ((findLinks 30).seq (findLinks 34)).unlessLT 38 2

private def permitted (i : ruralDivisions_aux_instance) (X : Set (Fin i.u)) :=
  {v | v ∈ i.coreAt i.u → v ∈ X}

private theorem permitted.sub (i : ruralDivisions_aux_instance) (X : Set (Fin i.u)) :
    ruralDivisions_aux_enlarge i.graph (i.coreAt i.u) X ⊆ i.permitted X := by
  rintro v (hx|⟨T,reg,_,hv⟩) hz
  · exact hx
  exact ((reg.inside hv).2 hz).elim

/-- Storage interface for the two searches. The masks leave every
deleted vertex available to both sides. -/
private structure sideTable (i : ruralDivisions_aux_instance) (r p q : ℕ)
    (m : ℕ → ℕ) (x t : Fin i.u) (X : Set (Fin i.u)) : Prop where
  base : m r = p
  src : m (r+1) = x.val
  dst : m (r+2) = t.val
  mask : m (r+3) = q
  allowed : ∀ z : Fin i.u, m (q+z.val) = if z ∈ i.permitted X then 1 else 0
  fresh : ∀ z : Fin i.u, depth (i := i) m p z = 0

private def reducedResult (i : ruralDivisions_aux_instance) (d : ℕ) (m : ℕ → ℕ) : Prop :=
  m 2 = 1 ∧ ((m 38 = 0 ∧ ¬ruralDivisions_aux_cross i.graph i.corners) ∨
    (m 38 = 2 ∧ 38 < m 27 ∧ 15+8*i.u < m 27 ∧ m 27+(15+8*i.u) ≤ (i.u+i.m+2)^d ∧
     m 28 = m 27 ∧ i.tables ((i.u+i.m+2)^d) m ∧ ∃ p q p' q' X Y,
       i.limit ≤ q ∧ q+i.u ≤ p ∧ p+3*i.u ≤ q' ∧ q'+i.u ≤ p' ∧ p'+3*i.u ≤ m 27 ∧
       ruralDivisions_aux_reduced i.graph i.corners (i.coreAt i.u) X Y ∧
       i.sideTable 30 p q m (i.corners 0) (i.corners 2) X ∧
       i.sideTable 34 p' q' m (i.corners 1) (i.corners 3) Y))

private theorem route.transport {b : ℕ} (h : route a r m P) (hr : 30 ≤ r ∧ r ≤ 34)
    (lift : a ≤ b) (regs : ∀ j, r ≤ j → j < r+4 → n j = m j)
    (table : ∀ j, 38 < j → j < a → n j = m j) : route b r n P := by
  have base := regs r le_rfl (by omega)
  have lo := h.low
  have hi := h.high
  refine ⟨by omega,by omega,(regs _ (by omega) (by omega)).trans h.src,
    (regs _ (by omega) (by omega)).trans h.vertices,
    (regs _ (by omega) (by omega)).trans h.edges,?_⟩
  intro j
  have := (P.v j.castSucc).isLt
  rw [base,table (m r+3*(P.v j.castSucc).val) (by omega) (by omega),
    table (m r+3*(P.v j.castSucc).val+1) (by omega) (by omega)]
  exact h.links j

private def restoreCost := linkCost 30 + linkCost 34 + 1

private theorem reducedResult.lift {d : ℕ} (h : i.reducedResult d m)
    (room : (i.u+i.m+2)^d ≤ B) (bound : ∀ j, m j ≤ B) :
    ∃ n, ruralDivisions_aux_runs restorePair B m (restoreCost*(i.u+1)*(i.m+i.u+1)) n ∧
      i.routeResult d n := by
  rcases h with ⟨unit,⟨flag,no⟩|⟨flag,lo,sep,cap,pos,raw,p,q,p',q',X,Y,
    low,mid,gap,mid',high,red,left,right⟩⟩
  · refine ⟨m,(ruralDivisions_aux_runs.skip (x := 38) (y := 2) bound (by omega)).mono ?_,
      unit,.inl ⟨flag,no⟩⟩
    unfold restoreCost
    exact Nat.one_le_iff_ne_zero.mpr (by positivity)
  have small : 49 ≤ i.limit := by unfold limit; omega
  have data : i.tables B m := ⟨raw.room.trans room,raw.unit,raw.vertices,raw.edges,raw.entry,
    raw.term,raw.heads,raw.links⟩
  have sx : i.sweepData B 30 p q (i.permitted X) m :=
    ⟨data,by decide,low,mid,by omega,left.base,left.mask,left.allowed⟩
  obtain ⟨_,_,tx,ty,_,a,c,b,e⟩ := ruralDivisions_aux_shortcuts (coreAt.properties i).2.1 red
  obtain ⟨v,r₁,save₁,P,hp,px,tab₁⟩ :=
    sx.find left.src left.dst left.fresh tx (permitted.sub i X) a c
  have saved (j) (hj : 34 ≤ j) (hj' : j < p ∨ p+3*i.u ≤ j) : v j = m j :=
    save₁ j (by omega) (by omega) (by omega) (by omega) hj'
  have data' : i.tables B v := data.change fun j hj ↦
    save₁ j (by omega) (by omega) (by omega) (by omega) (by omega)
  have sy : i.sweepData B 34 p' q' (i.permitted Y) v := by
    refine ⟨data',by decide,by omega,mid',by omega,?_,?_,?_⟩
    · exact (saved _ (by decide) (by omega)).trans right.base
    · exact (saved _ (by decide) (by omega)).trans right.mask
    exact fun z ↦ (saved _ (by omega) (by omega)).trans (right.allowed z)
  have clean (z : Fin i.u) : depth (i := i) v p' z = 0 :=
    (saved (p'+3*z.val+2) (by omega) (by omega)).trans (right.fresh z)
  obtain ⟨w,r₂,save₂,Q,hq,qy,tab₂⟩ := sy.find
    ((saved _ (by decide) (by omega)).trans right.src)
    ((saved _ (by decide) (by omega)).trans right.dst) clean ty (permitted.sub i Y) b e
  have restore := ruralDivisions_aux_effect.enter (x := 38) (y := 2)
    (by decide) (by decide) (by omega) (r₁.seq r₂)
  obtain ⟨n,run,_,same⟩ := restore m bound (fun _ _ ↦ rfl)
  have fixed (j) (hj : j = 2 ∨ j = 27 ∨ j = 28 ∨ j = 38) : n j = m j :=
    (same j (by omega)).symm.trans
      ((save₂ j (by omega) (by omega) (by omega) (by omega) (by omega)).trans
        (save₁ j (by omega) (by omega) (by omega) (by omega) (by omega)))
  have ptr := fixed 27 (by decide)
  refine ⟨n,run.mono ?_,(fixed 2 (by decide)).trans unit,
    .inr ⟨(fixed 38 (by decide)).trans flag,by omega,by omega,by omega,
      (fixed 28 (by decide)).trans (pos.trans ptr.symm),P,Q,?_,?_,hp,hq,
      liftedApart red hp hq (fun _ h ↦ px h) (fun _ h ↦ qy h)⟩⟩
  · unfold restoreCost
    rw [Nat.add_mul,Nat.add_mul,Nat.add_mul,Nat.add_mul]
    exact Nat.add_le_add le_rfl (by nlinarith)
  · apply tab₁.transport (by decide) (by omega) <;>
      intro j l u <;> exact (same _ (by omega)).symm.trans
        (save₂ j (by omega) (by omega) (by omega) (by omega) (by omega))
  exact tab₂.transport (by decide) (by omega) (fun j _ _ ↦ (same j (by omega)).symm)
    (fun j _ _ ↦ (same j (by omega)).symm)

theorem restoreRoutes
    (program : ∃ d, ruralDivisions_aux_fromLabels (fun i ↦ i.reducedResult d)) :
    ∃ d, ruralDivisions_aux_fromLabels (fun i ↦ i.routeResult d) := by
  obtain ⟨d,f,k,b,h⟩ := program
  refine ⟨d,f.seq restorePair,k+restoreCost,max b d,?_⟩
  intro i B room m bound state
  obtain ⟨w,run,res⟩ := h i B
    ((Nat.pow_le_pow_right (by omega) (le_max_left b d)).trans room) m bound state
  obtain ⟨n,write,out⟩ := res.lift
    ((Nat.pow_le_pow_right (by omega) (le_max_right b d)).trans room) (run.finalBound bound)
  refine ⟨n,(run.seq write).mono ?_,out⟩
  rw [Nat.add_mul k restoreCost,Nat.add_mul (k*(i.u+1))]

/-- Fill a fixed set of registers whose right sides use only the
remaining registers. This is a sequence of individual charged stores. -/
def loadFields (f : ℕ → ruralDivisions_aux_expr) :
    List ℕ → ruralDivisions_aux_fragment
  | [] => .empty
  | j::js => seq (ruralDivisions_aux_assign (lit j) (f j)) (loadFields f js)

theorem loadFields.run {f : ℕ → ruralDivisions_aux_expr} {v : ℕ → ℕ}
    (l : List ℕ) (unit : m 2 = 1) (free : 2 ∉ l)
    (read : ∀ w, (∀ j, j ∉ l → w j = m j) → ∀ j ∈ l,
      j ≤ B ∧ ruralDivisions_aux_expr.read B w 8 (f j) (v j)) :
    ∃ n, ruralDivisions_aux_effect (loadFields f l) B m (loadFields f l).length n ∧
      (∀ j ∈ l, n j = v j) ∧ ∀ j, j ∉ l → n j = m j := by
  induction l generalizing m with
  | nil => exact ⟨m,.empty,by simp,fun _ _ ↦ rfl⟩
  | cons j l ih =>
    obtain ⟨ne,off⟩ := not_or.mp (mt List.mem_cons.mpr free)
    obtain ⟨le,ok⟩ := read m (by simp) j List.mem_cons_self
    have write := ruralDivisions_aux_effect.assign unit (.lit (by decide) le) ok
    have same (w : ℕ → ℕ) (h : ∀ k, k ∉ l → w k = update m j (v j) k)
        (k) (hk : k ∉ j::l) : w k = m k :=
      (h _ (not_or.mp (mt List.mem_cons.mpr hk)).2).trans
        (Function.update_of_ne (not_or.mp (mt List.mem_cons.mpr hk)).1 _ _)
    obtain ⟨n,run,got,kept⟩ := ih ((Function.update_of_ne ne (v j) m).trans unit)
      off (fun w h k hk ↦ read w (same w h) k (List.mem_cons_of_mem _ hk))
    refine ⟨n,write.seq run,?_,same n kept⟩
    intro k hk
    by_cases inside : k ∈ l
    · exact got k inside
    have eq := (List.mem_cons.mp hk).resolve_right inside
    subst k
    exact (kept j inside).trans (Function.update_self ..)

def terminalExpr (j : Fin 4) :=
  peek (lit 42 +ᵣ lit 5 *ᵣ peek (lit 6) +ᵣ lit (2*j.val))

theorem tables.terminal (h : i.tables B m) (j : Fin 4) (hs : s ≤ 19) :
    ruralDivisions_aux_expr.read B m s (terminalExpr j) (i.corners j).val := by
  have room := h.room
  unfold limit at room
  exact .peek (.plus (.plus (.lit (by omega) (by omega)) (.times (.lit (by omega) (by omega))
    (.peek (.lit (by omega) (by omega)) (by decide) h.edges) (by omega)) (by omega))
    (.lit (by omega) (by omega)) (by omega)) (by omega) (h.term j)

private def fieldAddr (k : ℕ) := peek (lit 25) +ᵣ lit k *ᵣ peek (lit 4)

private def pairFields : List ℕ := [27,28,30,31,32,33,34,35,36,37]

private def pairExpr : ℕ → ruralDivisions_aux_expr
  | 27 | 28 => fieldAddr 8 +ᵣ lit 16
  | 30 => fieldAddr 1
  | 31 => terminalExpr 0
  | 32 => terminalExpr 2
  | 33 => peek (lit 25)
  | 34 => fieldAddr 5
  | 35 => terminalExpr 1
  | 36 => terminalExpr 3
  | 37 => fieldAddr 4
  | _ => lit 0

private def pairValue (i : ruralDivisions_aux_instance) (q : ℕ) : ℕ → ℕ
  | 27 | 28 => q+8*i.u+16
  | 30 => q+1*i.u
  | 31 => (i.corners 0).val
  | 32 => (i.corners 2).val
  | 33 => q
  | 34 => q+5*i.u
  | 35 => (i.corners 1).val
  | 36 => (i.corners 3).val
  | 37 => q+4*i.u
  | _ => 0

private def setPair := (loadFields pairExpr pairFields).unlessLT 38 2

private theorem pairExpr.read (h : i.tables B m) (ptr : m 25 = q) (room : q+8*i.u+16 ≤ B)
    (j : ℕ) (hj : j ∈ pairFields) :
    j ≤ B ∧ ruralDivisions_aux_expr.read B m 8 (pairExpr j) (i.pairValue q j) := by
  have low := h.room
  unfold limit at low
  have addr (k) (hk : k ≤ 8) :
      ruralDivisions_aux_expr.read B m 8 (fieldAddr k) (q+k*i.u) :=
    .plus (.peek (.lit (by decide) (by omega)) (by decide) ptr)
      (.times (.lit (by decide) (by omega))
        (.peek (.lit (by decide) (by omega)) (by decide) h.vertices)
        (by nlinarith)) (by nlinarith)
  have buffer := ruralDivisions_aux_expr.read.plus (addr 8 le_rfl)
    (.lit (by decide) (show 16 ≤ B by omega)) room
  simp [pairFields] at hj
  refine ⟨by omega,?_⟩
  rcases hj with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact buffer
  · exact buffer
  · exact addr 1 (by decide)
  · exact h.terminal 0 (by decide)
  · exact h.terminal 2 (by decide)
  · exact .peek (.lit (by decide) (by omega)) (by decide) ptr
  · exact addr 5 (by decide)
  · exact h.terminal 1 (by decide)
  · exact h.terminal 3 (by decide)
  exact addr 4 (by decide)

/-- Each side occupies four cells per vertex: a mask followed by room
for the successor table. Cell 25 points to the first mask. -/
def masks (i : ruralDivisions_aux_instance) (q : ℕ) (m : ℕ → ℕ)
    (X Y : Set (Fin i.u)) : Prop :=
  (∀ x : Fin i.u, m (q+x.val) = if x ∈ i.permitted X then 1 else 0) ∧
  (∀ x : Fin i.u, m (q+4*i.u+x.val) = if x ∈ i.permitted Y then 1 else 0) ∧
  ∀ j, q+i.u ≤ j → j < q+4*i.u ∨ q+5*i.u ≤ j ∧ j < q+8*i.u → m j = 0

def maskResult (i : ruralDivisions_aux_instance) (d : ℕ) (m : ℕ → ℕ) : Prop :=
  m 2 = 1 ∧ ((m 38 = 0 ∧ ¬ruralDivisions_aux_cross i.graph i.corners) ∨
    (m 38 = 2 ∧ i.tables ((i.u+i.m+2)^d) m ∧
      i.limit ≤ m 25 ∧ m 25 + 16*i.u + 31 ≤ (i.u+i.m+2)^d ∧
      ∃ X Y, ruralDivisions_aux_reduced i.graph i.corners (i.coreAt i.u) X Y ∧
        i.masks (m 25) m X Y))

private theorem maskResult.install {d : ℕ} (h : i.maskResult d m)
    (room : (i.u+i.m+2)^d ≤ B) (bound : ∀ j, m j ≤ B) :
    ∃ n, ruralDivisions_aux_runs setPair B m setPair.length n ∧ i.reducedResult d n := by
  rcases h with ⟨unit,⟨flag,no⟩|⟨flag,raw,low,cap,X,Y,red,ls,rs,fresh⟩⟩
  · exact ⟨m,(ruralDivisions_aux_runs.skip (x := 38) (y := 2) bound (by omega)).mono
      (Nat.le_add_right ..),unit,.inl ⟨flag,no⟩⟩
  have floor : 49 ≤ i.limit := by unfold limit; omega
  have outside (j : ℕ) (hj : j < 7 ∨ 39 ≤ j ∨ j = 25 ∨ j = 38) : j ∉ pairFields := by
    simp [pairFields]; omega
  have data : i.tables B m := ⟨raw.room.trans room,raw.unit,raw.vertices,raw.edges,raw.entry,
    raw.term,raw.heads,raw.links⟩
  obtain ⟨v,run,done,keep⟩ := loadFields.run (f := pairExpr) (v := i.pairValue (m 25))
    (B := B) pairFields unit (by decide) (fun w same ↦
      pairExpr.read (data.change (n := w) (fun j hj ↦ same j (outside j (by omega))))
        (same 25 (by decide)) (by omega))
  obtain ⟨n,steps,_,ag⟩ := run m bound (fun _ _ ↦ rfl)
  have same (j) (hj : j < 7 ∨ 39 ≤ j ∨ j = 25 ∨ j = 38) : n j = m j :=
    (ag j (by omega)).symm.trans (keep _ (outside _ hj))
  have state : i.tables ((i.u+i.m+2)^d) n :=
    raw.change (fun j hj ↦ same j (by omega))
  have val (j) (hj : j ∈ pairFields) : n j = i.pairValue (m 25) j := by
    have ne : ¬(j < 7) ∧ 23 ≤ j := by simp [pairFields] at hj; omega
    exact (ag j (.inr ne.2)).symm.trans (done j hj)
  have pos : n 27 = m 25+8*i.u+16 := val 27 (by decide)
  refine ⟨n,(ruralDivisions_aux_runs.enter (x := 38) (y := 2) bound (by omega) steps).mono
    (by unfold setPair ruralDivisions_aux_fragment.unlessLT; simp [Nat.add_comm]),state.unit,
    .inr ⟨(same 38 (by decide)).trans flag,by omega,by omega,by omega,
      (val 28 (by decide)).trans pos.symm,state,m 25+i.u,m 25,m 25+5*i.u,m 25+4*i.u,
      X,Y,low,le_rfl,by omega,by omega,by omega,red,?_,?_⟩⟩
  · refine ⟨?_,val 31 (by decide),val 32 (by decide),val 33 (by decide),
      fun z ↦ (same _ (by omega)).trans (ls z),?_⟩
    · simpa [pairValue] using val 30 (by decide)
    intro z
    exact (same (m 25+i.u+3*z.val+2) (by omega)).trans (fresh _ (by omega) (by omega))
  refine ⟨val 34 (by decide),val 35 (by decide),val 36 (by decide),val 37 (by decide),
    fun z ↦ (same _ (by omega)).trans (rs z),?_⟩
  intro z
  exact (same (m 25+5*i.u+3*z.val+2) (by omega)).trans (fresh _ (by omega) (by omega))

theorem installMasks
    (program : ∃ d, ruralDivisions_aux_fromLabels (fun i ↦ i.maskResult d)) :
    ∃ d, ruralDivisions_aux_fromLabels (fun i ↦ i.reducedResult d) := by
  obtain ⟨d,f,k,b,h⟩ := program
  refine ⟨d,f.seq setPair,k+setPair.length,max b d,?_⟩
  intro i B room m bound state
  obtain ⟨w,run,res⟩ := h i B
    ((Nat.pow_le_pow_right (by omega) (le_max_left b d)).trans room) m bound state
  obtain ⟨n,write,out⟩ := res.install
    ((Nat.pow_le_pow_right (by omega) (le_max_right b d)).trans room) (run.finalBound bound)
  refine ⟨n,(run.seq write).mono ?_,out⟩
  rw [Nat.add_mul k setPair.length,Nat.add_mul (k*(i.u+1))]
  exact Nat.add_le_add le_rfl ((Nat.le_mul_of_pos_right _ (Nat.succ_pos i.u)).trans
    (Nat.le_mul_of_pos_right _ (Nat.succ_pos (i.m+i.u))))

def indicator (P : Prop) : ℕ := if P then 1 else 0

theorem indicator.pos {P : Prop} : 0 < indicator P ↔ P := by
  by_cases h : P <;> simp [indicator,h]

theorem indicator.le (P : Prop) : indicator P ≤ 1 := by unfold indicator; split <;> omega

def equalBit (l r : ruralDivisions_aux_expr) :=
  lit 1 -ᵣ (l -ᵣ r) -ᵣ (r -ᵣ l)

theorem equalBit.read {l r : ruralDivisions_aux_expr} {x y : ℕ}
    (room : s ≤ 20) (lo : 1 ≤ B) (le : x ≤ B) (ge : y ≤ B)
    (left : ∀ u, s ≤ u → u ≤ s+2 → ruralDivisions_aux_expr.read B m u l x)
    (right : ∀ u, s ≤ u → u ≤ s+2 → ruralDivisions_aux_expr.read B m u r y) :
    ruralDivisions_aux_expr.read B m s (equalBit l r) (indicator (x = y)) := by
  have eq : indicator (x = y) = 1-(x-y)-(y-x) := by unfold indicator; split <;> omega
  rw [eq]
  exact .minus (.minus (.lit (by omega) lo)
    (.minus (left _ (by omega) (by omega)) (right _ (by omega) (by omega)) (by omega)) (by omega))
    (.minus (right _ (by omega) (by omega)) (left _ (by omega) (by omega)) (by omega)) (by omega)

private def permitBit (f : ruralDivisions_aux_expr) :=
  lit 1 -ᵣ (lit 1 -ᵣ peek statusAddr -ᵣ f)

private def putMask (b : Bool) (f : ruralDivisions_aux_expr) :=
  ruralDivisions_aux_assign (fieldAddr (if b then 4 else 0) +ᵣ peek (lit 23)) (permitBit f)

private def putMasks (f g : ruralDivisions_aux_expr) := seq (putMask false f) (putMask true g)

def outputMasks (f g : ruralDivisions_aux_expr) :=
  seq (ruralDivisions_aux_forEach 4 (putMasks f g)) (ruralDivisions_aux_assign (lit 38) (lit 2))

/-- An expression for one side need only be correct at retained
vertices. Outside the torso both masks are enabled. -/
def sideRead (i : ruralDivisions_aux_instance) (B q : ℕ) (m : ℕ → ℕ)
    (f : ruralDivisions_aux_expr) (X : Set (Fin i.u)) :=
  ∀ v, (∀ j, j < q → j ≠ 23 → v j = m j) → ∀ x : Fin i.u, v 23 = x.val →
    ∃ z, ruralDivisions_aux_expr.read B v 10 f z ∧ (x ∈ i.coreAt i.u → (0 < z ↔ x ∈ X))

structure maskInput (i : ruralDivisions_aux_instance) (B q : ℕ) (m : ℕ → ℕ) : Prop where
  data : i.tables B m
  low : i.flags+i.u ≤ q
  high : q+8*i.u ≤ B
  base : m 25 = q
  flags : m 32 = i.flags
  core : i.status m i.flags (i.coreAt i.u)

variable {X Y : Set (Fin i.u)} {f g : ruralDivisions_aux_expr}

theorem maskInput.floor (h : i.maskInput B q m) : 49 ≤ i.limit ∧ i.limit ≤ q := by
  have := h.low
  have := i.flagsLow
  unfold limit at *
  omega

theorem maskInput.keep (h : i.maskInput B q m)
    (same : ∀ j, j < q → j ≠ 23 → n j = m j) : i.maskInput B q n := by
  have := h.floor
  have := h.low
  have := i.flagsLow
  exact ⟨h.data.change (fun j hj ↦ same j (by omega) (by omega)),h.low,h.high,
    (same 25 (by omega) (by decide)).trans h.base,
    (same 32 (by omega) (by decide)).trans h.flags,
    fun x ↦ (same _ (by omega) (by omega)).trans (h.core x)⟩

private def maskAddr (i : ruralDivisions_aux_instance) (q : ℕ) (b : Bool) (x : Fin i.u) :=
  q+(if b then 4 else 0)*i.u+x.val

private theorem maskInput.put (h : i.maskInput B q m) (b : Bool)
    (read : i.sideRead B q m f X) (keep : ∀ j, j < q → j ≠ 23 → n j = m j) (idx : n 23 = x.val) :
    ruralDivisions_aux_effect (putMask b f) B n (putMask b f).length
      (update n (i.maskAddr q b x) (if x ∈ i.permitted X then 1 else 0)) := by
  obtain ⟨z,val,ok⟩ := read n keep x idx
  have hn := h.keep keep
  have := h.floor
  have := h.low
  have := h.high
  have := i.flagsLow
  let k : ℕ := if b then 4 else 0
  have mul : k*i.u ≤ 4*i.u := Nat.mul_le_mul_right _ (by unfold k; split <;> decide)
  have small : k ≤ 4 := by unfold k; split <;> decide
  unfold k at mul small
  have addr : ruralDivisions_aux_expr.read B n 7 (fieldAddr k +ᵣ peek (lit 23)) (i.maskAddr q b x) :=
    .plus (.plus (.peek (.lit (by decide) (by omega)) (by decide) hn.base)
      (.times (.lit (by decide) (by omega))
        (.peek (.lit (by decide) (by omega)) (by decide) hn.data.vertices) (by omega)) (by omega))
      (.peek (.lit (by decide) (by omega)) (by decide) idx) (by omega)
  have eq : (if x ∈ i.permitted X then 1 else 0) =
      1-(1-(if x ∈ i.coreAt i.u then 0 else 1)-z) := by
    by_cases hx : x ∈ i.coreAt i.u
    · have iff := ok hx
      simp only [permitted,Set.mem_setOf_eq,hx,true_implies,ite_true,← iff]
      split <;> omega
    simp [permitted,hx]
  rw [eq]
  exact .assign hn.data.unit addr
    (.minus (.lit (by decide) (by omega))
      (.minus (.minus (.lit (by decide) (by omega))
        (.peek (.plus (.peek (.lit (by decide) (by omega)) (by decide) hn.flags)
          (.peek (.lit (by decide) (by omega)) (by decide) idx) (by omega))
          (by omega) (hn.core x)) (by omega)) val (by omega)) (by omega))

private theorem maskInput.fill (h : i.maskInput B q m) (left : i.sideRead B q m f X)
    (right : i.sideRead B q m g Y)
    (zero : ∀ j, q+i.u ≤ j → j < q+4*i.u ∨ q+5*i.u ≤ j ∧ j < q+8*i.u → m j = 0) :
    ∃ n, ruralDivisions_aux_effect (outputMasks f g) B m
      (ruralDivisions_aux_forCost 4 i.u (putMasks f g).length +
        (ruralDivisions_aux_assign (lit 38) (lit 2)).length) n ∧
      i.tables B n ∧ n 25 = q ∧ n 38 = 2 ∧ i.masks q n X Y := by
  have := h.floor
  have := h.high
  let I (k : ℕ) (v : ℕ → ℕ) :=
    (∀ j, j < q → j ≠ 23 → v j = m j) ∧
    (∀ x : Fin i.u, x.val < k →
      v (q+x.val) = (if x ∈ i.permitted X then 1 else 0) ∧
      v (q+4*i.u+x.val) = (if x ∈ i.permitted Y then 1 else 0)) ∧
    ∀ j, q+i.u ≤ j → j < q+4*i.u ∨ q+5*i.u ≤ j ∧ j < q+8*i.u → v j = 0
  have start : I 0 m := ⟨fun _ _ _ ↦ rfl,fun _ h ↦ (Nat.not_lt_zero _ h).elim,zero⟩
  have index {k w} (s : I k w) (z) : I k (update w 23 z) := by
    refine ⟨fun j hj ne ↦ (Function.update_of_ne ne _ _).trans (s.1 j hj ne),?_,
      fun j hj off ↦ (Function.update_of_ne (by omega) _ _).trans (s.2.2 j hj off)⟩
    intro x hx
    rw [Function.update_of_ne (by omega),Function.update_of_ne (by omega)]
    exact s.2.1 x hx
  have step (x : Fin i.u) w (s : I x.val w) (idx : w 23 = x.val) :
      ∃ v, ruralDivisions_aux_effect (putMasks f g) B w (putMasks f g).length v ∧
        v 23 = x.val ∧ I (x.val+1) v := by
    let y := update w (q+x.val) (if x ∈ i.permitted X then 1 else 0)
    let z := update y (q+4*i.u+x.val) (if x ∈ i.permitted Y then 1 else 0)
    have keep (j) (hj : j < q) (ne : j ≠ 23) : y j = m j :=
      (Function.update_of_ne (by omega) _ _).trans (s.1 j hj ne)
    have pos : y 23 = x.val := (Function.update_of_ne (by omega) _ _).trans idx
    have a := h.put false left s.1 idx
    have b := h.put true right keep pos
    simp only [maskAddr,Bool.false_eq_true,ite_false,zero_mul,Nat.add_zero,ite_true] at a b
    have old (j) (l : j ≠ q+x.val) (r : j ≠ q+4*i.u+x.val) : z j = w j := by simp [z,y,l,r]
    refine ⟨z,a.seq b,(old 23 (by omega) (by omega)).trans idx,
      fun j hj ne ↦ (old j (by omega) (by omega)).trans (s.1 j hj ne),?_,
      fun j hj off ↦ (old j (by omega) (by omega)).trans (s.2.2 j hj off)⟩
    intro v hv
    rcases (Nat.lt_succ_iff.mp hv).eq_or_lt with eq|lt
    · obtain rfl : v = x := Fin.ext eq
      exact ⟨(Function.update_of_ne (by omega) _ _).trans (Function.update_self ..),
        Function.update_self ..⟩
    rw [old (q+v.val) (by omega) (by omega),old (q+4*i.u+v.val) (by omega) (by omega)]
    exact s.2.1 v lt
  obtain ⟨w,run,kept,bits,fresh⟩ := ruralDivisions_aux_effect.forEach I (by omega) (r := 4)
    (by decide) (by omega) start
    (fun s ↦ ⟨(h.keep s.1).data.unit,(h.keep s.1).data.vertices⟩) index step
  have hw := h.keep kept
  have flag := ruralDivisions_aux_effect.assign (B := B) hw.data.unit
    (.lit (by decide) (show 38 ≤ B by omega)) (.lit (by decide) (show 2 ≤ B by omega))
  exact ⟨_,run.seq flag,hw.data.write (.inl (by decide)) _,
    (Function.update_of_ne (by decide) _ _).trans hw.base,Function.update_self ..,
    fun x ↦ (Function.update_of_ne (by omega) _ _).trans (bits x x.isLt).1,
    fun x ↦ (Function.update_of_ne (by omega) _ _).trans (bits x x.isLt).2,
    fun j hj off ↦ (Function.update_of_ne (by omega) _ _).trans (fresh j hj off)⟩

def masksCost (f g : ruralDivisions_aux_expr) :=
  ruralDivisions_aux_forCost 4 1 (putMasks f g).length +
    (ruralDivisions_aux_assign (lit 38) (lit 2)).length

theorem maskInput.finish {d : ℕ} (h : i.maskInput B q m)
    (room : q+16*i.u+31 ≤ (i.u+i.m+2)^d)
    (left : i.sideRead B q m f X) (right : i.sideRead B q m g Y)
    (zero : ∀ j, q+i.u ≤ j → j < q+4*i.u ∨ q+5*i.u ≤ j ∧ j < q+8*i.u → m j = 0)
    (red : ruralDivisions_aux_reduced i.graph i.corners (i.coreAt i.u) X Y) :
    ∃ n, ruralDivisions_aux_effect (outputMasks f g) B m (masksCost f g*(i.u+1)) n ∧
      i.maskResult d n := by
  obtain ⟨n,run,data,ptr,ok,written⟩ := h.fill left right zero
  have := h.floor
  have table : i.tables ((i.u+i.m+2)^d) n := ⟨by omega,data.unit,data.vertices,
    data.edges,data.entry,data.term,data.heads,data.links⟩
  refine ⟨n,run.mono ?_,data.unit,.inr ⟨ok,table,by omega,by omega,X,Y,red,by rwa [ptr]⟩⟩
  rw [masksCost,Nat.add_mul]
  exact Nat.add_le_add (ruralDivisions_aux_forBound (Nat.le_succ _) (Nat.succ_pos _))
    (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))

theorem maskSpace (i : ruralDivisions_aux_instance) :
    i.counts i.u+i.m+16*i.u+31 ≤ (i.u+i.m+2)^19 := by
  let n := i.u+i.m+2
  have pos : 2 ≤ n := by unfold n; omega
  have core : i.counts i.u ≤ n^9 := i.countBound
  have dim : i.u+i.m+2 ≤ n^9 := Nat.le_self_pow (by decide) _
  have mul := Nat.mul_le_mul_left (n^9) (Nat.pow_le_pow_left pos 10)
  change _ ≤ n^19
  rw [show 19 = 9+10 from rfl,pow_add]
  norm_num at mul
  omega

def solves (i : ruralDivisions_aux_instance) (d B : ℕ) (m : ℕ → ℕ)
    (f : ruralDivisions_aux_fragment) (k : ℕ) :=
  ∃ n, ruralDivisions_aux_effect f B m (k*(i.u+1)*(i.m+i.u+1)) n ∧ i.maskResult d n

def chooseBy (e : ruralDivisions_aux_expr) (yes no : ruralDivisions_aux_fragment) :=
  ruralDivisions_aux_select (lit 0) e yes no

def choiceTime (e : ruralDivisions_aux_expr) (a b : ℕ) :=
  ruralDivisions_aux_selectTime (lit 0) e (a+b)

theorem solves.branch {d a b z : ℕ} {e : ruralDivisions_aux_expr} {P : Prop}
    {yes no : ruralDivisions_aux_fragment} (one : m 2 = 1)
    (read : ruralDivisions_aux_expr.read B m 8 e z) (bit : 0 < z ↔ P)
    (left : P → i.solves d B m yes a) (right : ¬P → i.solves d B m no b) :
    i.solves d B m (chooseBy e yes no) (choiceTime e a b) := by
  let u := (i.u+1)*(i.m+i.u+1)
  let s := ((lit 0).emit 7).length
  let t := (e.emit 8).length
  have pos : 0 < u := by unfold u; positivity
  have pad := Nat.le_mul_of_pos_right (s+t+3) pos
  have charge : choiceTime e a b * (i.u+1) * (i.m+i.u+1) =
      (s+t+3)*u + (a*(i.u+1)*(i.m+i.u+1) + b*(i.u+1)*(i.m+i.u+1)) := by
    change (s+(t+(a+b+3)))*(i.u+1)*(i.m+i.u+1) = _
    unfold u
    ring
  by_cases h : P
  · obtain ⟨n,run,out⟩ := left h
    refine ⟨n,(ruralDivisions_aux_effect.selectLeft one (.lit (by decide) (Nat.zero_le _))
      read (bit.mpr h) run).mono ?_,out⟩
    rw [charge]
    change s+(t+(1+(_+1))) ≤ _
    omega
  obtain ⟨n,run,out⟩ := right h
  refine ⟨n,(ruralDivisions_aux_effect.selectRight one (.lit (by decide) (Nat.zero_le _))
    read (le_of_not_gt (mt bit.mp h)) run out.1).mono ?_,out⟩
  rw [charge]
  change s+(t+(_+1+1+1)) ≤ _
  omega

theorem maskResult.agree {d : ℕ} (h : i.maskResult d m)
    (same : ruralDivisions_aux_agree 7 m n) : i.maskResult d n := by
  have unit := (same 2 (by decide)).symm.trans h.1
  have flag := (same 38 (by decide)).symm
  have ptr := (same 25 (by decide)).symm
  rcases h.2 with ⟨off,no⟩|⟨on,data,low,high,X,Y,red,l,r,z⟩
  · exact ⟨unit,.inl ⟨flag.trans off,no⟩⟩
  have floor : 49 ≤ i.limit := by unfold limit; omega
  refine ⟨unit,.inr ⟨flag.trans on,data.change (fun j hj ↦ (same j (by omega)).symm),
    by omega,by omega,X,Y,red,?_⟩⟩
  rw [ptr]
  exact ⟨fun x ↦ (same _ (by omega)).symm.trans (l x),
    fun x ↦ (same _ (by omega)).symm.trans (r x),
    fun j hj off ↦ (same _ (by omega)).symm.trans (z j hj off)⟩

variable {L : List (Fin i.u × Fin i.u)}

variable {b : Bool}

variable {F : List (Option (Fin i.u) × List (Option (Fin i.u)))}
  {w : Option (Fin i.u)} {l : List (Option (Fin i.u))}

variable {P₀ : Option (Fin i.u) → ℕ × ℕ}

variable {V₀ : List (Fin i.u)}

variable {V₁ : List (Fin i.u)}

section

open GraphRAM

variable {body : ruralDivisions_aux_fragment} {l r d t : ℕ} {w : ℕ → ℕ}

/-- Hopcroft and Tarjan, Lemma 14. A loop iteration may take
variable time. Charge the comparison to that iteration even on exit. -/
theorem loopExit (hl : l < 7 ∨ 23 ≤ l) (hr : r < 7 ∨ 23 ≤ r)
    (step : ruralDivisions_aux_effect body B m d n) (exit : n r ≤ n l) :
    ruralDivisions_aux_effect (body.againLT l r) B m (d+1) n := by
  intro v hv eq
  obtain ⟨z,run,hz,same⟩ := step v hv eq
  refine ⟨z,?_,hz,same⟩
  intro code p fit
  obtain ⟨inside,tail⟩ := ruralDivisions_aux_contains.split
    (a := body.place p) (b := [.branchLT l r p]) fit
  rw [body.size] at tail
  have test : code[p+body.length]? = some (.branchLT l r p) := tail 0 _ rfl
  obtain ⟨k,hk,history⟩ := run code p inside
  have stop : z r ≤ z l := by rwa [← same r hr,← same l hl]
  have last : ruralDivisions_aux_cpuHistory code B (p+body.length) z 1
      (p+(body.length+1)) z :=
    .next test (by simp [GraphRAM.step,not_lt.mpr stop,Nat.add_assoc]) hz .done
  exact ⟨k+1,Nat.succ_le_succ hk,history.append last⟩

theorem loopContinue (hl : l < 7 ∨ 23 ≤ l) (hr : r < 7 ∨ 23 ≤ r)
    (step : ruralDivisions_aux_effect body B m d n) (more : n l < n r)
    (rest : ruralDivisions_aux_effect (body.againLT l r) B n t w) :
    ruralDivisions_aux_effect (body.againLT l r) B m (d+1+t) w := by
  intro v hv eq
  obtain ⟨z,run,hz,same⟩ := step v hv eq
  obtain ⟨u,again,hu,out⟩ := rest z hz same
  refine ⟨u,?_,hu,out⟩
  intro code p fit
  obtain ⟨inside,tail⟩ := ruralDivisions_aux_contains.split
    (a := body.place p) (b := [.branchLT l r p]) fit
  rw [body.size] at tail
  have test : code[p+body.length]? = some (.branchLT l r p) := tail 0 _ rfl
  obtain ⟨k,hk,history⟩ := run code p inside
  have take : z l < z r := by rwa [← same l hl,← same r hr]
  have back : ruralDivisions_aux_cpuHistory code B (p+body.length) z 1 p z :=
    .next test (by simp [GraphRAM.step,take]) hz .done
  obtain ⟨a,ha,finish⟩ := again code p fit
  exact ⟨k+1+a,Nat.add_le_add (Nat.succ_le_succ hk) ha,(history.append back).append finish⟩

end

/-! ### Bounded arithmetic for the crossing extractor

Graph Minors XIII (8.1) needs a two-paths search in time O((u+1)(m+u+1)).
The simple graph has at most u² edges, so the logarithmic word bound
in the two-paths specification allows a fixed number of digits in the
least radix b with u < b³. We store the quotients of each word by
successive powers of b. Only division of three digits by at most two
digits needs a table. The b⁵ entries are constructed once by advancing
the quotient in each column. Since b³ ≤ 8u, the cost fits the same bound.

`compile` simulates the word program with a constant factor in time.
`adjacencyLists` builds its input from the labelled multigraph and
`unpack` converts its answer to the masks used by `restoreRoutes`.
`bridge` combines all three bounds. The separate Appendix A simulation
is applied to the resulting graph program by `ruralDivisions_aux_runPaths`. -/

namespace radix

section

variable {B D n d a b : ℕ}

private theorem split (a D : ℕ) : a = a / D * D + a % D := by
  rw [Nat.mul_comm,Nat.add_comm,Nat.mod_add_div]

theorem bounds (a : ℕ) (pos : 0 < D) :
    a / D * D ≤ a ∧ a < (a / D + 1)*D := by
  have eq := split a D
  have lt := Nat.mod_lt a pos
  rw [Nat.add_mul,one_mul]
  omega

theorem floor (pos : 0 < D) (lo : b*D ≤ a) (hi : a < (b+1)*D) : a / D = b := by
  exact le_antisymm (Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul pos).mpr hi))
    ((Nat.le_div_iff_mul_le pos).mpr lo)

private theorem addHigh (a b : ℕ) (pos : 0 < D) :
    (a+b)/D = a/D + b/D + indicator (D ≤ a%D + b%D) := by
  have ea := split a D
  have eb := split b D
  have la := Nat.mod_lt a pos
  have lb := Nat.mod_lt b pos
  unfold indicator
  split <;> apply floor pos <;> simp only [Nat.add_mul,one_mul,zero_mul] <;> omega

private theorem subHigh (a b : ℕ) (pos : 0 < D) :
    (a-b)/D = a/D - b/D - indicator (a%D < b%D) := by
  have ea := split a D
  have eb := split b D
  have la := Nat.mod_lt a pos
  have lb := Nat.mod_lt b pos
  unfold indicator
  split <;> apply floor pos <;> simp only [Nat.add_mul,Nat.sub_mul,one_mul,zero_mul] <;> omega

/-- At most one more radix digit is needed for a carry. -/
private theorem carry (a : ℕ) (pos : 0 < D) (small : b < B) :
    a/D*b ≤ a*b/D ∧ a*b/D - a/D*b < B := by
  obtain ⟨lo,hi⟩ := bounds a pos
  have lower : a/D*b*D ≤ a*b := by
    rw [Nat.mul_right_comm]
    exact Nat.mul_le_mul_right _ lo
  have upper : a*b < (a/D*b+B)*D := calc
    _ ≤ (a/D+1)*D*b := Nat.mul_le_mul_right _ hi.le
    _ = (a/D*b+b)*D := by ring
    _ < _ := Nat.mul_lt_mul_of_pos_right (Nat.add_lt_add_left small _) pos
  have := (Nat.div_lt_iff_lt_mul pos).mpr upper
  exact ⟨(Nat.le_div_iff_mul_le pos).mpr lower,by omega⟩

private theorem nextHigh (a : ℕ) (pos : 0 < D) (small : b < B) :
    a*b/(D*B) = a/(D*B)*b + ((a/D%B)*b + (a*b/D-a/D*b))/B := by
  let c := a*b/D-a/D*b
  have h : a*b/D = (a/D/B*b)*B + (a/D%B*b+c) := by
    have eq : a/D*b = (a/D/B*b)*B + a/D%B*b := by
      rw [Nat.mul_right_comm,← Nat.add_mul,← split]
    have := (carry a pos small).1
    unfold c
    omega
  rw [← Nat.div_div_eq_div_mul,← Nat.div_div_eq_div_mul]
  have pb : 0 < B := by omega
  calc
    _ = ((a/D%B*b+c)+(a/D/B*b)*B)/B := congrArg (· / B) (h.trans (Nat.add_comm ..))
    _ = _ := by rw [Nat.add_mul_div_right _ _ pb,Nat.add_comm]

/-- One long-division step. The leading two digits of the divisor
suffice to get the next quotient digit to within one. -/
private theorem trial (pos : 0 < d) (scale : 0 < D) (short : n < B*d)
    (leading : D = 1 ∨ B ≤ d/D) :
    n/d = n/D/(d/D) - indicator (n < n/D/(d/D)*d) := by
  rcases leading with rfl|le
  · simp only [Nat.div_one,indicator,not_lt.mpr (bounds n pos).1,ite_false,Nat.sub_zero]
  have large : 0 < B := Nat.pos_of_ne_zero (fun e ↦ by simp [e] at short)
  have big : 0 < d/D := large.trans_le le
  let q := n/d
  let p := n/D/(d/D)
  obtain ⟨lo,hi⟩ := bounds n pos
  have lower : q ≤ p := by
    apply (Nat.le_div_iff_mul_le big).mpr
    apply (Nat.le_div_iff_mul_le scale).mpr
    rw [Nat.mul_assoc]
    exact (Nat.mul_le_mul_left _ (bounds d scale).1).trans lo
  have next : q+1 ≤ B := (Nat.div_lt_iff_lt_mul pos).mpr short
  have cap : n < (q+2)*(d/D)*D := calc
    _ < (q+1)*d := hi
    _ ≤ (q+1)*((d/D+1)*D) := Nat.mul_le_mul_left _ (bounds d scale).2.le
    _ = ((q+1)*(d/D)+(q+1))*D := by ring
    _ ≤ ((q+1)*(d/D)+d/D)*D := Nat.mul_le_mul_right _
      (Nat.add_le_add_left (next.trans le) _)
    _ = _ := by ring
  have upper : p < q+2 := (Nat.div_lt_iff_lt_mul big).mpr
    ((Nat.div_lt_iff_lt_mul scale).mpr cap)
  have iff : n < p*d ↔ q < p := (Nat.div_lt_iff_lt_mul pos).symm
  have adjust (a b : ℕ) (l : a ≤ b) (r : b < a+2) :
      a = b - indicator (a < b) := by unfold indicator; split <;> omega
  change q = p - indicator (n < p*d)
  rw [iff]
  exact adjust q p lower upper

end
end radix

namespace radix

/-- Uniform, fixed length scalar computations on a family of inputs.
The last closure rule reads the small quotient table, with numerator
and denominator bounded separately. -/
structure Kit (Ω : Type) where
  base : Ω → ℕ
  large : ∀ i, 2 ≤ base i
  reach : (Ω → ℕ) → Prop
  unit : reach (fun _ ↦ 1)
  size : reach base
  add {x y : Ω → ℕ} : reach x → reach y → reach (fun i ↦ x i + y i)
  sub {x y : Ω → ℕ} : reach x → reach y → reach (fun i ↦ x i - y i)
  mul {x y : Ω → ℕ} : reach x → reach y → reach (fun i ↦ x i * y i)
  table {x y : Ω → ℕ} : reach x → reach y → (∀ i, x i < base i ^ 3) →
    (∀ i, y i < base i ^ 2) → reach (fun i ↦ x i / y i)

def Kit.Word {Ω : Type} (G : Kit Ω) (x : Ω → ℕ) :=
  ∀ j : ℕ, G.reach (fun i ↦ x i / G.base i ^ j)

section

variable {Ω : Type} (G : Kit Ω) {x y : Ω → ℕ}

private theorem Kit.pos (i : Ω) : 0 < G.base i := lt_of_lt_of_le (by decide) (G.large i)

theorem Kit.replace {x y : Ω → ℕ} (h : G.reach x) (eq : ∀ i, x i = y i) :
    G.reach y := (funext eq : x = y) ▸ h

private theorem Kit.zero : G.reach (fun _ ↦ 0) :=
  G.replace (G.sub G.unit G.unit) (by simp)

private theorem Kit.power (j : ℕ) : G.reach (fun i ↦ G.base i ^ j) := by
  induction j with
  | zero => simpa using G.unit
  | succ j ih => exact G.replace (G.mul ih G.size) (fun _ ↦ (pow_succ ..).symm)

private theorem Kit.lt (hx : G.reach x) (hy : G.reach y) :
    G.reach (fun i ↦ indicator (x i < y i)) := by
  apply G.replace (G.sub G.unit (G.sub G.unit (G.sub hy hx)))
  intro i
  unfold indicator
  split <;> omega

private theorem Kit.le (hx : G.reach x) (hy : G.reach y) :
    G.reach (fun i ↦ indicator (x i ≤ y i)) := by
  apply G.replace (G.sub G.unit (G.lt hy hx))
  intro i
  unfold indicator
  split <;> split <;> omega

private theorem Kit.branch {P : Ω → Prop} (test : G.reach (fun i ↦ indicator (P i)))
    (left : G.reach x) (right : G.reach y) :
    G.reach (fun i ↦ if P i then x i else y i) := by
  apply G.replace (G.add (G.mul test left) (G.mul (G.sub G.unit test) right))
  intro i
  by_cases h : P i <;> simp [h,indicator]

variable {G}

theorem Kit.Word.raw (h : G.Word x) : G.reach x := by simpa using h 0

private theorem Kit.Word.low (h : G.Word x) (j : ℕ) :
    G.reach (fun i ↦ x i % G.base i^j) := by
  apply G.replace (G.sub h.raw (G.mul (h j) (G.power j)))
  intro i
  exact (congrArg (· - x i / G.base i^j * G.base i^j) (split (x i) (G.base i^j))).trans
    (Nat.add_sub_cancel_left ..)

private theorem Kit.Word.tail (h : G.Word x) : G.Word (fun i ↦ x i / G.base i) := by
  intro j
  apply G.replace (h (j+1))
  intro i
  rw [pow_succ',Nat.div_div_eq_div_mul]

private theorem Kit.Word.shift (h : G.Word x) : G.Word (fun i ↦ x i * G.base i) := by
  rintro (_|j)
  · simpa using G.mul h.raw G.size
  apply G.replace (h j)
  intro i
  rw [pow_succ',← Nat.div_div_eq_div_mul,Nat.mul_div_cancel _ (G.pos i)]

theorem Kit.Word.add (hx : G.Word x) (hy : G.Word y) : G.Word (fun i ↦ x i + y i) :=
  fun j ↦ G.replace (G.add (G.add (hx j) (hy j))
    (G.le (G.power j) (G.add (hx.low j) (hy.low j))))
    (fun i ↦ (addHigh _ _ (pow_pos (G.pos i) j)).symm)

private theorem Kit.Word.sub (hx : G.Word x) (hy : G.Word y) : G.Word (fun i ↦ x i - y i) :=
  fun j ↦ G.replace (G.sub (G.sub (hx j) (hy j)) (G.lt (hx.low j) (hy.low j)))
    (fun i ↦ (subHigh _ _ (pow_pos (G.pos i) j)).symm)

private theorem Kit.digit (G : Kit Ω) (h : G.reach x) (lt : ∀ i, x i < G.base i) : G.Word x := by
  rintro (_|j)
  · simpa using h
  exact G.replace G.zero fun i ↦ (Nat.div_eq_of_lt ((lt i).trans_le
    (Nat.le_self_pow (by omega) _))).symm

private theorem Kit.Word.timesDigit (hx : G.Word x) (hy : G.reach y)
    (lt : ∀ i, y i < G.base i) : G.Word (fun i ↦ x i * y i) := by
  intro j
  induction j with
  | zero => simpa using G.mul hx.raw hy
  | succ j ih =>
    have digit := G.sub (hx j) (G.mul (hx (j+1)) G.size)
    have digitEq (i) : x i / G.base i ^ j - x i / G.base i ^ (j+1) * G.base i =
        x i / G.base i ^ j % G.base i := by
      rw [pow_succ,← Nat.div_div_eq_div_mul]
      have := split (x i / G.base i ^ j) (G.base i)
      omega
    have a := G.add (G.mul (G.replace digit digitEq) hy) (G.sub ih (G.mul (hx j) hy))
    have low (i) : x i / G.base i ^ j % G.base i * y i +
        (x i*y i/G.base i^j - x i/G.base i^j*y i) < G.base i ^ 3 := by
      have more := (carry (x i) (pow_pos (G.pos i) j) (lt i)).2
      have one := Nat.mod_lt (x i / G.base i^j) (G.pos i)
      have bd := Nat.mul_le_mul one.le (lt i).le
      have ge := G.large i
      nlinarith
    have small (i) : G.base i < G.base i^2 := by have := G.large i; nlinarith
    apply G.replace (G.add (G.mul (hx (j+1)) hy) (G.table a G.size low small))
    intro i
    rw [pow_succ]
    exact (nextHigh (x i) (pow_pos (G.pos i) j) (lt i)).symm

theorem Kit.Word.product (hx : G.Word x) (hy : G.Word y)
    (d : ℕ) (bound : ∀ i, y i < G.base i ^ d) : G.Word (fun i ↦ x i * y i) := by
  induction d generalizing y with
  | zero =>
    intro j
    apply G.replace G.zero
    intro i
    have h := bound i
    rw [pow_zero] at h
    simp [show y i = 0 by omega]
  | succ d ih =>
    have tail := ih hy.tail fun i ↦ (Nat.div_lt_iff_lt_mul (G.pos i)).mpr
      (by rw [← pow_succ]; exact bound i)
    have front := hx.timesDigit (hy.low 1) (fun i ↦ by simpa using Nat.mod_lt (y i) (G.pos i))
    have eq : (fun i ↦ x i * (y i / G.base i) * G.base i + x i * (y i % G.base i^1)) =
        (fun i ↦ x i * y i) := by
      funext i
      rw [pow_one,Nat.mul_assoc,← Nat.mul_add,← split]
    exact eq ▸ tail.shift.add front

end
end radix

namespace radix

section

variable {Ω : Type} {G : Kit Ω} {x y : Ω → ℕ}

/-- Form the rows of the quotient table only for small arguments.
Both arguments are set to zero outside the selected range. -/
private theorem Kit.cutDiv (G : Kit Ω) (hx : G.reach x) (hy : G.reach y) :
    G.reach (fun i ↦ if x i < G.base i^3 then
      (if y i < G.base i^2 then x i / y i else 0) else 0) := by
  have a := G.branch (G.lt hx (G.power 3)) hx G.zero
  have b := G.branch (G.lt hy (G.power 2)) hy G.zero
  apply G.replace (G.table a b ?_ ?_)
  · intro i
    by_cases p : x i < G.base i^3 <;> by_cases q : y i < G.base i^2 <;> simp [p,q]
  · intro i
    split
    · assumption
    exact pow_pos (G.pos i) _
  intro i
  split
  · assumption
  exact pow_pos (G.pos i) _

private theorem Kit.Word.smallDiv (hx : G.Word x) (hy : G.Word y) (pos : ∀ i, 0 < y i)
    (short : ∀ i, x i < G.base i * y i) (d : ℕ) (bound : ∀ i, y i < G.base i ^ d) :
    G.Word (fun i ↦ x i / y i) := by
  have row (j : ℕ) : ∃ v, G.reach v ∧ ∀ i, y i / G.base i^j < G.base i^2 →
      (j = 0 ∨ G.base i ≤ y i / G.base i^j) → v i = x i / y i := by
    have q := G.cutDiv (hx j) (hy j)
    refine ⟨_,G.sub q (G.lt hx.raw (G.mul q hy.raw)),?_⟩
    intro i small big
    have H := pow_pos (G.pos i) j
    have low : x i / G.base i^j < G.base i^3 := by
      apply (Nat.div_lt_iff_lt_mul H).mpr
      have le := (Nat.div_lt_iff_lt_mul H).mp small
      rw [show G.base i^3 = G.base i * G.base i^2 by ring, Nat.mul_assoc]
      exact (short i).trans_le (Nat.mul_le_mul_left _ le.le)
    simp only [ite_eq_left low,ite_eq_left small]
    exact (trial (pos i) H (short i) (big.imp_left fun e ↦ by rw [e,pow_zero])).symm
  have find (j : ℕ) : ∃ v, G.reach v ∧
      ∀ i, y i / G.base i^j < G.base i^2 → v i = x i / y i := by
    induction j with
    | zero =>
      obtain ⟨v,ok,read⟩ := row 0
      exact ⟨v,ok,fun i hi ↦ read i hi (.inl rfl)⟩
    | succ j ih =>
      obtain ⟨v,ok,read⟩ := row (j+1)
      obtain ⟨u,prev,get⟩ := ih
      refine ⟨_,G.branch (G.lt (hy j) (G.power 2)) prev ok,?_⟩
      intro i small
      split
      · exact get i (by assumption)
      next large =>
        apply read i small
        right
        rw [pow_succ,← Nat.div_div_eq_div_mul]
        exact (Nat.le_div_iff_mul_le (G.pos i)).mpr (by rw [← sq]; exact le_of_not_gt large)
  exact G.digit (G.replace (Classical.choose_spec (find d)).1
    (fun i ↦ (Classical.choose_spec (find d)).2 i (by
      rw [Nat.div_eq_of_lt (bound i)]
      exact pow_pos (G.pos i) _)))
    fun i ↦ (Nat.div_lt_iff_lt_mul (pos i)).mpr (short i)

end
end radix

namespace radix

private theorem lowerDigit {B x y : ℕ} (base : 0 < B) (pos : 0 < y) :
    let q := x / B / y
    let r := x - q*B*y
    r < B*y ∧ x / y = q*B + r/y := by
  intro q r
  have facts := bounds x (Nat.mul_pos base pos)
  rw [← Nat.div_div_eq_div_mul,Nat.add_mul,one_mul,← Nat.mul_assoc] at facts
  change q*B*y ≤ x ∧ x < q*B*y + B*y at facts
  have eq : x = r+q*B*y := by unfold r; omega
  refine ⟨by unfold r; omega,?_⟩
  calc
    _ = (r+q*B*y)/y := congrArg (· / y) eq
    _ = _ := by rw [Nat.add_mul_div_right _ _ pos,Nat.add_comm]

section

variable {Ω : Type} {G : Kit Ω} {x y : Ω → ℕ}

private theorem Kit.Word.quotient (hx : G.Word x) (hy : G.Word y) (pos : ∀ i, 0 < y i)
    (d e : ℕ) (yBound : ∀ i, y i < G.base i^e) (xBound : ∀ i, x i < G.base i^d) :
    G.Word (fun i ↦ x i / y i) := by
  induction d generalizing x with
  | zero =>
    intro j
    apply G.replace G.zero
    intro i
    have h := xBound i
    rw [pow_zero] at h
    simp [show x i = 0 by omega]
  | succ d ih =>
    have tail := ih hx.tail fun i ↦ (Nat.div_lt_iff_lt_mul (G.pos i)).mpr
      (by rw [← pow_succ]; exact xBound i)
    have rem := hx.sub (tail.shift.product hy e yBound)
    have digit := rem.smallDiv hy pos (fun i ↦ (lowerDigit (x := x i) (G.pos i) (pos i)).1)
      e yBound
    intro j
    exact G.replace ((tail.shift.add digit) j) fun i ↦ congrArg (· / G.base i ^ j)
      (lowerDigit (x := x i) (G.pos i) (pos i)).2.symm

private theorem Kit.Word.modulus (hx : G.Word x) (hy : G.Word y) (pos : ∀ i, 0 < y i)
    (d e : ℕ) (yBound : ∀ i, y i < G.base i^e) (xBound : ∀ i, x i < G.base i^d) :
    G.Word (fun i ↦ x i % y i) := by
  have quo := hx.quotient hy pos d e yBound xBound
  intro j
  apply G.replace ((hx.sub (quo.product hy e yBound)) j)
  intro i
  have eq : x i - x i / y i * y i = x i % y i := by have := split (x i) (y i); omega
  exact congrArg (· / G.base i ^ j) eq

end
end radix

namespace radix

section

variable {Ω : Type} {G : Kit Ω} {x y : Ω → ℕ}

private theorem Kit.flag (G : Kit Ω) {P : Ω → Prop}
    (h : G.reach (fun i ↦ indicator (P i))) : G.Word (fun i ↦ indicator (P i)) :=
  G.digit h fun i ↦ (indicator.le _).trans_lt (G.large i)

private theorem Kit.literal (G : Kit Ω) (a : ℕ) : G.Word (fun _ ↦ a) := by
  induction a with
  | zero => exact G.digit G.zero G.pos
  | succ a ih => exact ih.add (G.digit G.unit G.large)

private theorem Kit.Word.min (hx : G.Word x) (hy : G.Word y) :
    G.Word (fun i ↦ Nat.min (x i) (y i)) := by
  intro j
  apply G.replace (G.branch (G.le hx.raw hy.raw) (hx j) (hy j))
  intro i
  split
  · next le => exact congrArg (· / G.base i ^ j) (Nat.min_eq_left le).symm
  next gt => exact congrArg (· / G.base i ^ j) (Nat.min_eq_right (le_of_not_ge gt)).symm

private theorem Kit.Word.equal (hx : G.Word x) (hy : G.Word y) :
    G.Word (fun i ↦ indicator (x i = y i)) := by
  apply G.flag
  apply G.replace (G.mul (G.le hx.raw hy.raw) (G.le hy.raw hx.raw))
  intro i
  rcases lt_trichotomy (x i) (y i) with h|h|h
  · simp [indicator,h.le,h.ne,not_le.mpr h]
  · simp [indicator,h]
  simp [indicator,h.le,h.ne',not_le.mpr h]

open GraphMinor.Compute in
private theorem Kit.Word.binary (hx : G.Word x) (hy : G.Word y) (v : Ω → ℕ)
    {w : Ω → ℕ} (d : ℕ) (bx : ∀ i, x i < G.base i^d) (by' : ∀ i, y i < G.base i^d)
    (op : BinOp) (ok : ∀ i, op.eval (w i) (x i) (y i) = some (v i)) : G.Word v := by
  have raw (i) : op.raw (x i) (y i) = some (v i) := by
    have eq := ok i
    unfold BinOp.eval at eq
    cases read : op.raw (x i) (y i) with
    | none => simp [read] at eq
    | some a =>
      rw [read] at eq
      rw [(checkWord_eq_some.mp eq).2]
  have get {u : Ω → ℕ} (repr : G.Word u)
      (eq : ∀ i, op.raw (x i) (y i) = some (u i)) : G.Word v := by
    have same : u = v := funext fun i ↦ Option.some.inj ((eq i).symm.trans (raw i))
    exact same ▸ repr
  cases op with
  | add => exact get (hx.add hy) (fun _ ↦ rfl)
  | sub => exact get (hx.sub hy) (fun _ ↦ rfl)
  | mul => exact get (hx.product hy d by') (fun _ ↦ rfl)
  | eq => exact get (hx.equal hy) (fun i ↦ by simp [BinOp.raw,indicator])
  | lt => exact get (G.flag (G.lt hx.raw hy.raw)) (fun i ↦ by simp [BinOp.raw,indicator])
  | le => exact get (G.flag (G.le hx.raw hy.raw)) (fun i ↦ by simp [BinOp.raw,indicator])
  | div =>
    have pos (i) : 0 < y i := Nat.pos_of_ne_zero fun eq ↦ by
      have := raw i; simp [BinOp.raw,eq] at this
    exact get (hx.quotient hy pos d d by' bx)
      (fun i ↦ by simp [BinOp.raw,(pos i).ne'])
  | mod =>
    have pos (i) : 0 < y i := Nat.pos_of_ne_zero fun eq ↦ by
      have := raw i; simp [BinOp.raw,eq] at this
    exact get (hx.modulus hy pos d d by' bx)
      (fun i ↦ by simp [BinOp.raw,(pos i).ne'])

end
end radix

namespace radix

open GraphMinor.Compute

/-- Storage assumptions for expressions in the word program. Even
an array read followed by truncation is taken from a bounded array,
as is the case for the initial lists and after every word write. -/
structure View {Ω : Type} (G : Kit Ω) (d : ℕ) (w : Ω → ℕ)
    (s : Ω → State) : Prop where
  fit : ∀ i, 2 ^ w i ≤ G.base i ^ d
  reg : ∀ r, G.Word (fun i ↦ (s i).regs r)
  len : ∀ a, G.Word (fun i ↦ ((s i).arrs a).length)
  cell : ∀ a x, G.Word x → ∀ h : ∀ i, x i < ((s i).arrs a).length,
    G.Word (fun i ↦ ((s i).arrs a)[x i]'(h i))

section

variable {Ω : Type} {G : Kit Ω} {d : ℕ} {w : Ω → ℕ} {s : Ω → State}

private theorem evalRead {a : ℕ} {e : GraphMinor.Compute.Expr} {b : ℕ} {v : State} {n : ℕ}
    (h : (GraphMinor.Compute.Expr.read a e).eval b v = some n) :
    ∃ i, e.eval b v = some i ∧ ∃ l : i < (v.arrs a).length, (v.arrs a)[i]'l = n := by
  simp only [GraphMinor.Compute.Expr.eval] at h
  cases he : e.eval b v with
  | none => simp [he] at h
  | some i =>
    rw [he] at h
    dsimp only at h
    split at h
    · next hi => exact ⟨i,rfl,hi,(checkWord_eq_some.mp h).2⟩
    contradiction

private theorem evalCap {a : ℕ} {e f : GraphMinor.Compute.Expr} {b : ℕ} {v : State} {n : ℕ}
    (h : (GraphMinor.Compute.Expr.readMin a e f).eval b v = some n) :
    ∃ i c, e.eval b v = some i ∧ f.eval b v = some c ∧
      ∃ l : i < (v.arrs a).length, Nat.min ((v.arrs a)[i]'l) c = n := by
  simp only [GraphMinor.Compute.Expr.eval] at h
  cases he : e.eval b v with
  | none => simp [he] at h
  | some i =>
    cases hf : f.eval b v with
    | none => simp [he,hf] at h
    | some c =>
      rw [he,hf] at h
      dsimp only at h
      split at h
      · next hi => exact ⟨i,c,rfl,rfl,hi,(checkWord_eq_some.mp h).2⟩
      contradiction

private theorem evalBin {op : GraphMinor.Compute.BinOp} {e f : GraphMinor.Compute.Expr}
    {b : ℕ} {v : State} {n : ℕ}
    (h : (GraphMinor.Compute.Expr.op op e f).eval b v = some n) :
    ∃ i j, e.eval b v = some i ∧ f.eval b v = some j ∧ op.eval b i j = some n := by
  simp only [GraphMinor.Compute.Expr.eval] at h
  cases he : e.eval b v with
  | none => simp [he] at h
  | some i =>
    cases hf : f.eval b v with
    | none => simp [he,hf] at h
    | some j =>
      rw [he,hf] at h
      exact ⟨i,j,rfl,rfl,h⟩

theorem View.expression (h : View G d w s) (e : GraphMinor.Compute.Expr)
    {v : Ω → ℕ} (ok : ∀ i, e.eval (w i) (s i) = some (v i)) : G.Word v := by
  induction e generalizing v with
  | const n =>
    have eq : (fun _ : Ω ↦ n) = v := funext fun i ↦ (checkWord_eq_some.mp (ok i)).2
    exact eq ▸ G.literal n
  | reg r =>
    have eq : (fun i ↦ (s i).regs r) = v := funext fun i ↦ (checkWord_eq_some.mp (ok i)).2
    exact eq ▸ h.reg r
  | len a =>
    have eq : (fun i ↦ ((s i).arrs a).length) = v := funext fun i ↦ (checkWord_eq_some.mp (ok i)).2
    exact eq ▸ h.len a
  | read a e ih =>
    choose x read l eq using fun i ↦ evalRead (ok i)
    exact (funext eq) ▸ h.cell a x (ih read) l
  | readMin a e f ih jh =>
    choose x c read lim l eq using fun i ↦ evalCap (ok i)
    exact (funext eq) ▸ (h.cell a x (ih read) l).min (jh lim)
  | op op e f ih jh =>
    choose x y left right active using fun i ↦ evalBin (ok i)
    exact (ih left).binary (jh right) v d
      (fun i ↦ (GraphMinor.Compute.Expr.eval_lt (left i)).trans_le (h.fit i))
      (fun i ↦ (GraphMinor.Compute.Expr.eval_lt (right i)).trans_le (h.fit i)) op active

end
end radix

namespace radix

open Function (update)
open ruralDivisions_aux_expr (lit peek)
open ruralDivisions_aux_fragment (seq)

/-- Cell 30 holds the start of the workspace and bounds the radix in 31.
Past that point even offsets store the tables and the word state, odd
offsets form a stack of temporary values for the expression compiler. -/
structure Workspace (m : ℕ → ℕ) : Prop where
  unit : m 2 = 1
  start : 40 ≤ m 30
  large : 2 ≤ m 31
  small : m 31 ≤ m 30

def tmp (s : ℕ) := peek (lit 30) +ᵣ lit (2*s+1)

def address (x : ruralDivisions_aux_expr) := peek (lit 30) +ᵣ lit 2 *ᵣ x

def Clean (m n : ℕ → ℕ) (s : ℕ) :=
  ∀ a, (∀ k ≥ s, a ≠ m 30 + (2*k+1)) → n a = m a

section

variable {m n v : ℕ → ℕ} {s t a B : ℕ}

theorem Clean.low (h : Clean m n s) (ha : a ≤ m 30) : n a = m a :=
  h a (by intros; omega)

private theorem Clean.live (h : Clean m n s) (x : ℕ) :
    n (m 30 + 2*x) = m (m 30 + 2*x) := h _ (by intros; omega)

private theorem Clean.prev (h : Clean m n s) (lt : t < s) :
    n (m 30 + (2*t+1)) = m (m 30 + (2*t+1)) := h _ (by intros; omega)

theorem Clean.keep (h : Clean m n s) (w : Workspace m) : Workspace n := by
  have := w.start
  constructor <;> simp only [h.low (show 2 ≤ m 30 by omega),h.low (show 30 ≤ m 30 by omega),
    h.low (show 31 ≤ m 30 by omega)] <;>
    first | exact w.unit | exact w.start | exact w.large | exact w.small

private theorem Clean.trans (h : Clean m n s) (g : Clean n v t) (w : Workspace m)
    (le : s ≤ t) : Clean m v s := by
  intro a safe
  refine (g a ?_).trans (h a safe)
  rw [h.low (show 30 ≤ m 30 from le_trans (by decide) w.start)]
  exact fun k hk ↦ safe k (le.trans hk)

theorem Clean.write (m : ℕ → ℕ) (s x : ℕ) :
    Clean m (update m (m 30+(2*s+1)) x) s :=
  fun _ safe ↦ Function.update_of_ne (safe s le_rfl) _ _

theorem Workspace.tmpRead (w : Workspace m) (space : m 30+(2*s+1) ≤ B) (ha : a ≤ 19) :
    ruralDivisions_aux_expr.read B m a (tmp s) (m 30+(2*s+1)) := by
  have := w.start
  exact .plus (.peek (.lit (by omega) (by omega)) (by decide) rfl)
    (.lit (by omega) (by omega)) space

theorem Workspace.peekTmp (w : Workspace m) (space : m 30+(2*s+1) ≤ B)
    (ha : a ≤ 19) {x : ℕ} (eq : m (m 30+(2*s+1)) = x) :
    ruralDivisions_aux_expr.read B m a (peek (tmp s)) x := by
  have := w.start
  exact .peek (w.tmpRead space ha) (.inr (by omega)) eq

theorem Workspace.addrRead (w : Workspace m) {e : ruralDivisions_aux_expr}
    {x : ℕ} (space : m 30 + 2*x ≤ B) (ha : a ≤ 19)
    (val : ruralDivisions_aux_expr.read B m (a+2) e x) :
    ruralDivisions_aux_expr.read B m a (address e) (m 30+2*x) := by
  have := w.start
  exact .plus (.peek (.lit (by omega) (by omega)) (by decide) rfl)
    (.times (.lit (by omega) (by omega)) val (by omega)) space

end

structure Inputs (Ω : Type) where
  mem : Ω → ℕ → ℕ
  valid : ∀ i, Workspace (mem i)

section

variable {Ω : Type} (F : Inputs Ω) {x y : Ω → ℕ}

def Inputs.size (i : Ω) := F.mem i 30

def Inputs.rad (i : Ω) := F.mem i 31

def Inputs.Fits (x : Ω → ℕ) := ∃ d : ℕ, ∀ i, x i ≤ F.size i ^ d

private theorem Inputs.large (i : Ω) : 2 ≤ F.size i := le_trans (by decide) (F.valid i).start

private theorem Inputs.inc (i : Ω) {a b : ℕ} (h : a ≤ b) :
    F.size i ^ a ≤ F.size i ^ b :=
  Nat.pow_le_pow_right (lt_of_lt_of_le (by decide) (F.large i)) h

theorem Inputs.constant (n : ℕ) : F.Fits (fun _ ↦ n) := by
  refine ⟨n,fun i ↦ le_trans (Nat.lt_two_pow_self (n := n)).le ?_⟩
  exact Nat.pow_le_pow_left (F.large i) n

theorem Inputs.fitsSize : F.Fits F.size := ⟨1,fun _ ↦ by simp⟩

variable {F}

theorem Inputs.Fits.le (h : F.Fits x) (le : ∀ i, y i ≤ x i) : F.Fits y :=
  let ⟨d,b⟩ := h
  ⟨d,fun i ↦ (le i).trans (b i)⟩

theorem Inputs.Fits.add (h : F.Fits x) (g : F.Fits y) :
    F.Fits (fun i ↦ x i + y i) := by
  obtain ⟨d,b⟩ := h
  obtain ⟨e,c⟩ := g
  refine ⟨max d e + 1,fun i ↦ ?_⟩
  rw [pow_succ]
  have l := (b i).trans (F.inc i (le_max_left d e))
  have r := (c i).trans (F.inc i (le_max_right d e))
  exact le_trans (by omega : x i + y i ≤ F.size i ^ max d e * 2)
    (Nat.mul_le_mul_left _ (F.large i))

private theorem Inputs.Fits.mul (h : F.Fits x) (g : F.Fits y) :
    F.Fits (fun i ↦ x i * y i) := by
  obtain ⟨d,b⟩ := h
  obtain ⟨e,c⟩ := g
  exact ⟨d+e,fun i ↦ by rw [pow_add]; exact Nat.mul_le_mul (b i) (c i)⟩

/-- A scalar computation can be started with any values in the temporary
cells. The time is fixed before the input and the stack below s survives. -/
def Inputs.Code (F : Inputs Ω) (x : Ω → ℕ) (s : ℕ) (p : ruralDivisions_aux_fragment)
    (d : ℕ) := ∀ i B, F.size i ^ d ≤ B → ∀ m, Clean (F.mem i) m 0 →
      ∃ n, ruralDivisions_aux_effect p B m p.length n ∧ Clean m n s ∧
        n (m 30+(2*s+1)) = x i

structure Inputs.Ready (F : Inputs Ω) (x : Ω → ℕ) : Prop where
  fits : F.Fits x
  emit : ∀ s, ∃ p d, F.Code x s p d

theorem Inputs.Ready.load {a : ℕ} (h : F.Fits x) (live : a < 7 ∨ 23 ≤ a)
    (low : a ≤ 40) (get : ∀ i, F.mem i a = x i) : F.Ready x := by
  refine ⟨h,fun s ↦ ?_⟩
  obtain ⟨d,b⟩ := F.fitsSize.add (F.constant (2*s+1))
  refine ⟨ruralDivisions_aux_assign (tmp s) (peek (lit a)),d,?_⟩
  intro i B room m ok
  have w := ok.keep (F.valid i)
  have lo := (F.valid i).start
  have l : m 30 + (2*s+1) ≤ B := by rw [ok.low (by omega)]; exact (b i).trans room
  have := w.start
  exact ⟨_,ruralDivisions_aux_effect.assign w.unit (w.tmpRead l (by decide))
    (.peek (.lit (by decide) (by omega)) live ((ok.low (by omega)).trans (get i))),
    Clean.write _ _ _,Function.update_self ..⟩

end
end radix

namespace radix

open Function (update)
open ruralDivisions_aux_expr (lit peek)
open ruralDivisions_aux_fragment (seq)

section

variable {Ω : Type} {F : Inputs Ω} {x y : Ω → ℕ}

private theorem Inputs.Ready.binary (op : ruralDivisions_aux_alu) (l : F.Ready x)
    (r : F.Ready y) (h : F.Fits (fun i ↦ op.eval (x i) (y i))) :
    F.Ready (fun i ↦ op.eval (x i) (y i)) := by
  refine ⟨h,fun s ↦ ?_⟩
  obtain ⟨p,d,left⟩ := l.emit s
  obtain ⟨q,e,right⟩ := r.emit (s+1)
  obtain ⟨j,b⟩ := (F.fitsSize.add (F.constant (2*(s+1)+1))).add h
  let finish := ruralDivisions_aux_assign (tmp s)
    (.bin op (peek (tmp s)) (peek (tmp (s+1))))
  refine ⟨seq (seq p q) finish,d+e+j,?_⟩
  intro i B room m clean
  have w := clean.keep (F.valid i)
  have m30 : m 30 = F.size i := clean.low (le_trans (by decide) (F.valid i).start)
  obtain ⟨n,L,hn,xn⟩ := left i B ((F.inc i (by omega : d ≤ d+e+j)).trans room) m clean
  have n30 := hn.low (le_trans (by decide : 30 ≤ 40) w.start)
  obtain ⟨v,R,hv,yv⟩ := right i B ((F.inc i (by omega : e ≤ d+e+j)).trans room)
    n (clean.trans hn (F.valid i) (Nat.zero_le _))
  have same := hn.trans hv w (Nat.le_succ _)
  have v30 := same.low (le_trans (by decide : 30 ≤ 40) w.start)
  have live := same.keep w
  have xv := hv.prev (Nat.lt_succ_self s)
  rw [n30,xn] at xv
  rw [n30] at yv
  have bd : F.size i + (2*(s+1)+1) + op.eval (x i) (y i) ≤ B :=
    (b i).trans ((F.inc i (by omega : j ≤ d+e+j)).trans room)
  have write : ruralDivisions_aux_effect finish B v finish.length
      (update v (v 30+(2*s+1)) (op.eval (x i) (y i))) :=
    .assign live.unit (live.tmpRead (by omega) (by decide))
      (.bin (live.peekTmp (by omega) (by decide) (by rw [v30]; exact xv))
        (live.peekTmp (by omega) (by decide) (by rw [v30]; exact yv)) (by omega))
  refine ⟨_,(L.seq R).seq write,same.trans (Clean.write _ _ _) w le_rfl,?_⟩
  rw [v30,Function.update_self]

theorem Inputs.Ready.add (l : F.Ready x) (r : F.Ready y) :
    F.Ready (fun i ↦ x i + y i) := binary .add l r (l.fits.add r.fits)

private theorem Inputs.Ready.sub (l : F.Ready x) (r : F.Ready y) :
    F.Ready (fun i ↦ x i - y i) := binary .sub l r (l.fits.le (fun _ ↦ Nat.sub_le ..))

theorem Inputs.Ready.mul (l : F.Ready x) (r : F.Ready y) :
    F.Ready (fun i ↦ x i * y i) := binary .mul l r (l.fits.mul r.fits)

theorem Inputs.Ready.read (l : F.Ready x) (h : F.Fits y)
    (get : ∀ i, F.mem i (F.size i+2*x i) = y i) : F.Ready y := by
  refine ⟨h,fun s ↦ ?_⟩
  obtain ⟨p,d,code⟩ := l.emit s
  obtain ⟨j,b⟩ := (F.fitsSize.add (F.constant (2*s+1))).add ((F.constant 2).mul l.fits)
  let fetch := ruralDivisions_aux_assign (tmp s) (peek (address (peek (tmp s))))
  refine ⟨seq p fetch,d+j,?_⟩
  intro i B room m clean
  have w := clean.keep (F.valid i)
  have m30 : m 30 = F.size i := clean.low (le_trans (by decide) (F.valid i).start)
  obtain ⟨n,L,hn,xn⟩ := code i B ((F.inc i (Nat.le_add_right ..)).trans room) m clean
  have n30 := hn.low (le_trans (by decide : 30 ≤ 40) w.start)
  have live := hn.keep w
  have bd : F.size i + (2*s+1) + 2*x i ≤ B :=
    (b i).trans ((F.inc i (Nat.le_add_left ..)).trans room)
  have actual : n (n 30+2*x i) = y i := by
    rw [n30,hn.live,m30]
    exact (clean.live _).trans (get i)
  have := live.start
  have write : ruralDivisions_aux_effect fetch B n fetch.length
      (update n (n 30+(2*s+1)) (y i)) :=
    .assign live.unit (live.tmpRead (by omega) (by decide))
      (.peek (live.addrRead (by omega) (by decide)
        (live.peekTmp (by omega) (by decide) (by rw [n30]; exact xn))) (.inr (by omega)) actual)
  refine ⟨_,L.seq write,hn.trans (Clean.write _ _ _) w le_rfl,?_⟩
  rw [n30,Function.update_self]

private theorem Inputs.one (F : Inputs Ω) : F.Ready (fun _ ↦ 1) :=
  .load (F.constant 1) (a := 2) (by decide) (by decide) (fun i ↦ (F.valid i).unit)

private theorem Inputs.base (F : Inputs Ω) : F.Ready F.rad :=
  .load (F.fitsSize.le (fun i ↦ (F.valid i).small)) (a := 31) (by decide) (by decide)
    (fun _ ↦ rfl)

theorem Inputs.number (F : Inputs Ω) (k : ℕ) : F.Ready (fun _ ↦ k) := by
  induction k with
  | zero => simpa using F.one.sub F.one
  | succ k ih => exact ih.add F.one

end

def rowKey (b x y : ℕ) := 2*(x*(b*b)+y)

def Table (m : ℕ → ℕ) :=
  ∀ x y, x < m 31 ^ 3 → y < m 31 ^ 2 → m (m 30+2*rowKey (m 31) x y) = x / y

def Inputs.kit {Ω : Type} (F : Inputs Ω) (h : ∀ i, Table (F.mem i)) : Kit Ω where
  base := F.rad
  large i := (F.valid i).large
  reach := F.Ready
  unit := F.one
  size := F.base
  add := Inputs.Ready.add
  sub := Inputs.Ready.sub
  mul := Inputs.Ready.mul
  table {x y} hx hy lx ly :=
    ((F.number 2).mul ((hx.mul (F.base.mul F.base)).add hy)).read
      (hx.fits.le (fun _ ↦ Nat.div_le_self ..)) (fun i ↦ h i _ _ (lx i) (ly i))

end radix

namespace radix

open GraphMinor.Compute

/-- Pairing by disjoint intervals between consecutive squares. Names for
registers, array lengths and indexed cells have different residues. -/
def pair (a b : ℕ) := (a+b)*(a+b)+a

def reg (r : ℕ) := 3*r

def len (a : ℕ) := 3*a+1

def cell (a k : ℕ) := 3*pair a k+2

def key (r j : ℕ) := 2*pair r j+1

private theorem pair_lt {a b c d : ℕ} (h : a+b < c+d) : pair a b < pair c d := by
  have bound := Nat.mul_le_mul (show a+b+1 ≤ c+d from h) (show a+b+1 ≤ c+d from h)
  unfold pair
  nlinarith

private theorem pair_inj {a b c d : ℕ} (h : pair a b = pair c d) : a = c ∧ b = d := by
  rcases lt_trichotomy (a+b) (c+d) with l|e|r
  · exact False.elim ((pair_lt l).ne h)
  · unfold pair at h
    rw [e] at h
    omega
  exact False.elim ((pair_lt r).ne h.symm)

private theorem key_inj {a b c d : ℕ} (h : key a b = key c d) : a = c ∧ b = d := by
  unfold key at h
  exact pair_inj (by omega : pair a b = pair c d)

theorem cell_inj {a b c d : ℕ} (h : cell a b = cell c d) : a = c ∧ b = d := by
  unfold cell at h
  exact pair_inj (by omega : pair a b = pair c d)

def Stored (m : ℕ → ℕ) (d r v : ℕ) :=
  v < m 31 ^ d ∧ ∀ j < d, m (m 30+2*key r j) = v / m 31 ^ j

structure Model (d w : ℕ) (m : ℕ → ℕ) (s : State) : Prop extends Workspace m where
  lookup : Table m
  fit : 2 ^ w ≤ m 31 ^ d
  regs : ∀ r, Stored m d (reg r) (s.regs r)
  lengths : ∀ a, Stored m d (len a) (s.arrs a).length
  entries : ∀ a k, ∀ h : k < (s.arrs a).length, Stored m d (cell a k) ((s.arrs a)[k]'h)

section

variable {Ω : Type} {F : Inputs Ω} {x y : Ω → ℕ} {d : ℕ}

private theorem Inputs.Ready.pairing (hx : F.Ready x) (hy : F.Ready y) :
    F.Ready (fun i ↦ pair (x i) (y i)) := ((hx.add hy).mul (hx.add hy)).add hx

theorem Inputs.Ready.entry (a : ℕ) (hx : F.Ready x) :
    F.Ready (fun i ↦ cell a (x i)) :=
  ((F.number 3).mul ((F.number a).pairing hx)).add (F.number 2)

theorem Inputs.Ready.index (hx : F.Ready x) (j : ℕ) :
    F.Ready (fun i ↦ key (x i) j) :=
  ((F.number 2).mul (hx.pairing (F.number j))).add F.one

private theorem Inputs.fromStore (h : ∀ i, Table (F.mem i)) (kx : F.Ready x)
    (mem : ∀ i, Stored (F.mem i) d (x i) (y i)) : (F.kit h).Word y := by
  intro j
  by_cases small : j < d
  · refine (kx.index j).read ⟨d,fun i ↦ ?_⟩ (fun i ↦ (mem i).2 j small)
    exact (Nat.div_le_self _ _).trans ((mem i).1.le.trans (Nat.pow_le_pow_left
      (F.valid i).small d))
  apply (F.kit h).replace (F.kit h).zero
  exact fun i ↦ (Nat.div_eq_of_lt ((mem i).1.trans_le (Nat.pow_le_pow_right
    (lt_of_lt_of_le (by decide : 0 < 2) (F.valid i).large) (le_of_not_gt small)))).symm

theorem Inputs.view {w : Ω → ℕ} {s : Ω → State} (F : Inputs Ω)
    (m : ∀ i, Model d (w i) (F.mem i) (s i)) :
    View (F.kit (fun i ↦ (m i).lookup)) d w s := by
  refine ⟨fun i ↦ (m i).fit,fun r ↦ ?_,fun a ↦ ?_,fun a x hx l ↦ ?_⟩
  · exact Inputs.fromStore _ (F.number (reg r)) (fun i ↦ (m i).regs r)
  · exact Inputs.fromStore _ (F.number (len a)) (fun i ↦ (m i).lengths a)
  exact Inputs.fromStore _ (Inputs.Ready.entry a hx.raw) (fun i ↦ (m i).entries a _ (l i))

end
end radix

namespace radix

open Function (update)
open ruralDivisions_aux_expr (lit peek)
open ruralDivisions_aux_fragment (seq)

section

variable {Ω : Type} {F : Inputs Ω} {m n v : ℕ → ℕ} {x : Ω → ℕ} {B r d : ℕ}

/-- Stage a whole tuple before committing any of its components. An
assignment may read the same array cell that it is about to overwrite. -/
private theorem Inputs.batch (F : Inputs Ω) (x : ℕ → Ω → ℕ) (k : ℕ)
    (h : ∀ j < k, F.Ready (x j)) :
    ∃ (p : ruralDivisions_aux_fragment) (e : ℕ), ∀ i B, F.size i ^ e ≤ B →
      ∃ n, ruralDivisions_aux_effect p B (F.mem i) p.length n ∧ Clean (F.mem i) n 0 ∧
        ∀ j < k, n (F.size i+(2*j+1)) = x j i := by
  induction k with
  | zero => exact ⟨.empty,0,fun i B _ ↦ ⟨_,.empty,fun _ _ ↦ rfl,by simp⟩⟩
  | succ k ih =>
    obtain ⟨p,e,stage⟩ := ih (fun j hj ↦ h j (by omega))
    obtain ⟨q,f,next⟩ := (h k (by omega)).emit k
    refine ⟨seq p q,e+f,fun i B room ↦ ?_⟩
    obtain ⟨n,L,hn,vals⟩ := stage i B ((F.inc i (Nat.le_add_right ..)).trans room)
    obtain ⟨v,R,hv,val⟩ := next i B ((F.inc i (Nat.le_add_left ..)).trans room) n hn
    refine ⟨_,L.seq R,hn.trans hv (F.valid i) (Nat.zero_le k),?_⟩
    have ne : n 30 = F.size i := hn.low ((show 30 ≤ 40 by decide).trans (F.valid i).start)
    intro j hj
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with lt|rfl
    · have same := hv.prev lt
      rw [ne] at same
      exact same.trans (vals _ lt)
    rwa [ne] at val

structure Writes (m n : ℕ → ℕ) (r : ℕ) : Prop where
  low : ∀ a, a ≤ m 30 → n a = m a
  live : ∀ z, (∀ j, z ≠ key r j) → n (m 30+2*z) = m (m 30+2*z)

theorem Writes.base (h : Writes m n r) (w : Workspace m) :
    n 30 = m 30 ∧ n 31 = m 31 := by
  have := w.start
  exact ⟨h.low _ (by omega),h.low _ (by omega)⟩

theorem Writes.keep (h : Writes m n r) (w : Workspace m) : Workspace n := by
  have := w.start
  obtain ⟨a,b⟩ := h.base w
  exact ⟨(h.low 2 (by omega)).trans w.unit,by rw [a]; exact w.start,
    by rw [b]; exact w.large,by rw [a,b]; exact w.small⟩

theorem Writes.table (h : Writes m n r) (w : Workspace m) (tab : Table m) : Table n := by
  obtain ⟨a,b⟩ := h.base w
  unfold Table
  rw [a,b]
  intro x y hx hy
  exact (h.live _ (by intro j; unfold rowKey key; omega)).trans (tab x y hx hy)

theorem Writes.save (h : Writes m n r) (w : Workspace m) {z t : ℕ}
    (ne : t ≠ r) (s : Stored m d t z) : Stored n d t z := by
  obtain ⟨a,b⟩ := h.base w
  unfold Stored
  rw [a,b]
  exact ⟨s.1,fun j hj ↦ (h.live _ (fun k eq ↦ ne (key_inj eq).1)).trans (s.2 j hj)⟩

private theorem Writes.pre (h : Writes n v r) (w : Workspace m) (c : Clean m n 0) :
    Writes m v r := by
  have l := c.low ((show 30 ≤ 40 by decide).trans w.start)
  refine ⟨fun a ha ↦ (h.low a (by omega)).trans (c.low ha),fun z hz ↦ ?_⟩
  have eq := h.live z hz
  rw [l] at eq
  exact eq.trans (c.live z)

private def storeOne (j : ℕ) :=
  ruralDivisions_aux_assign (address (peek (tmp (2*j)))) (peek (tmp (2*j+1)))

private def store : ℕ → ruralDivisions_aux_fragment
  | 0 => .empty
  | j+1 => seq (store j) (storeOne j)

private theorem store.run (w : Workspace m) (r z d : ℕ)
    (values : ∀ j < d, m (m 30 + (2*(2*j)+1)) = key r j ∧
      m (m 30 + (2*(2*j+1)+1)) = z / m 31 ^ j)
    (space : ∀ j < d, m 30+(2*(2*j+1)+1) ≤ B ∧ m 30+2*key r j ≤ B) :
    ∃ n, ruralDivisions_aux_effect (store d) B m (store d).length n ∧
      Writes m n r ∧ (∀ j, n (m 30+(2*j+1)) = m (m 30+(2*j+1))) ∧
      ∀ j < d, n (m 30+2*key r j) = z / m 31 ^ j := by
  induction d with
  | zero => exact ⟨_,.empty,⟨fun _ _ ↦ rfl,fun _ _ ↦ rfl⟩,fun _ ↦ rfl,by simp⟩
  | succ k ih =>
    obtain ⟨n,L,kept,temp,done⟩ := ih (fun j h ↦ values j (by omega))
      (fun j h ↦ space j (by omega))
    have live := kept.keep w
    have lo := w.start
    have a := (kept.base w).1
    obtain ⟨l,r'⟩ := values k (Nat.lt_succ_self _)
    obtain ⟨sm,lg⟩ := space k (Nat.lt_succ_self _)
    have read : ruralDivisions_aux_expr.read B n 7 (address (peek (tmp (2*k))))
        (m 30+2*key r k) := by
      rw [← a]
      exact live.addrRead (by omega) (by decide)
        (live.peekTmp (by omega) (by decide) (by rw [a,temp,l]))
    have R : ruralDivisions_aux_effect (storeOne k) B n (storeOne k).length
        (update n (m 30+2*key r k) (z / m 31 ^ k)) :=
      .assign live.unit read (live.peekTmp (by omega) (by decide) (by rw [a,temp,r']))
    refine ⟨_,L.seq R,⟨?_,?_⟩,?_,?_⟩
    · intro j hj
      rw [Function.update_of_ne (show j ≠ m 30+2*key r k by unfold key; omega)]
      exact kept.low j hj
    · intro y hy
      rw [Function.update_of_ne (show m 30+2*y ≠ m 30+2*key r k by have := hy k; omega)]
      exact kept.live y hy
    · intro j
      rw [Function.update_of_ne (show m 30+(2*j+1) ≠ m 30+2*key r k by omega),temp]
    intro j hj
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with lt|rfl
    · have ne : key r j ≠ key r k := fun e ↦ lt.ne (key_inj e).2
      rw [Function.update_of_ne (show m 30+2*key r j ≠ m 30+2*key r k by omega)]
      exact done j lt
    exact Function.update_self ..

end
end radix

namespace radix

open GraphMinor.Compute

section

variable {Ω : Type} {F : Inputs Ω} {x y : Ω → ℕ} {d : ℕ}

private theorem Inputs.limit (F : Inputs Ω) (v : ℕ → Ω → ℕ) (k : ℕ)
    (ok : ∀ j < k, F.Fits (v j)) : ∃ e : ℕ, ∀ i j, j < k → v j i ≤ F.size i ^ e := by
  induction k with
  | zero => exact ⟨0,by simp⟩
  | succ k ih =>
    obtain ⟨a,l⟩ := ih fun j hj ↦ ok j (by omega)
    obtain ⟨b,r⟩ := ok k (Nat.lt_succ_self _)
    refine ⟨a+b,fun i j hj ↦ ?_⟩
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with h|rfl
    · exact (l i j h).trans (F.inc i (Nat.le_add_right ..))
    exact (r i).trans (F.inc i (Nat.le_add_left ..))

theorem Inputs.write (F : Inputs Ω) (d : ℕ) (hx : F.Ready x)
    (hy : ∀ j, F.Ready (fun i ↦ y i / F.rad i ^ j)) (small : ∀ i, y i < F.rad i ^ d) :
    ∃ (p : ruralDivisions_aux_fragment) (e : ℕ), ∀ i B, F.size i ^ e ≤ B →
      ∃ n, ruralDivisions_aux_effect p B (F.mem i) p.length n ∧
        Writes (F.mem i) n (x i) ∧ Stored n d (x i) (y i) := by
  let requests := fun j : ℕ ↦ if j % 2 = 0 then (fun i ↦ key (x i) (j/2))
    else (fun i ↦ y i / F.rad i ^ (j/2))
  have staged (j : ℕ) (_ : j < 2*d) : F.Ready (requests j) := by
    unfold requests
    split
    · exact hx.index _
    exact hy _
  obtain ⟨p,e,prep⟩ := F.batch requests (2*d) staged
  obtain ⟨a,cap⟩ := F.limit (fun j i ↦ F.size i + (2*(2*j+1)+1) + 2*key (x i) j) d
    (fun j _ ↦ (F.fitsSize.add (F.constant _)).add ((F.constant 2).mul (hx.index j).fits))
  refine ⟨p.seq (store d),e+a,fun i B room ↦ ?_⟩
  obtain ⟨n,L,h,vals⟩ := prep i B ((F.inc i (Nat.le_add_right ..)).trans room)
  have live := h.keep (F.valid i)
  have lo := (F.valid i).start
  have ne : n 30 = F.size i := h.low (by omega)
  have nr : n 31 = F.rad i := h.low (by omega)
  have values (j) (hj : j < d) : n (n 30+(2*(2*j)+1)) = key (x i) j ∧
      n (n 30+(2*(2*j+1)+1)) = y i / n 31 ^ j := by
    rw [ne,nr,vals _ (by omega),vals _ (by omega)]
    simp only [requests,show (2*j)%2 = 0 by omega,show (2*j+1)%2 ≠ 0 by omega,
      show 2*j/2 = j by omega,show (2*j+1)/2 = j by omega,↓reduceIte,and_self]
  have space (j) (hj : j < d) : n 30+(2*(2*j+1)+1) ≤ B ∧ n 30+2*key (x i) j ≤ B := by
    have r := (cap i j hj).trans ((F.inc i (Nat.le_add_left ..)).trans room)
    omega
  obtain ⟨v,R,w,_,data⟩ := store.run live (x i) (y i) d values space
  refine ⟨_,L.seq R,w.pre (F.valid i) h,?_⟩
  unfold Stored
  rw [(w.base live).1,(w.base live).2]
  exact ⟨by rw [nr]; exact small i,data⟩

end
end radix

namespace radix

open GraphMinor.Compute
open Function (update)

section

variable {m n v : ℕ → ℕ} {s : State} {d w r a k x z : ℕ}

/-- The compiled program only needs cells 23 and 24 for control. -/
def Frame (m n : ℕ → ℕ) :=
  ∀ j, j ≤ m 30 → j ≠ 23 → j ≠ 24 → n j = m j

theorem Frame.refl (m : ℕ → ℕ) : Frame m m := fun _ _ _ _ ↦ rfl

theorem Frame.trans (h : Frame m n) (g : Frame n v) (l : 40 ≤ m 30) : Frame m v := by
  have eq := h 30 (by omega) (by decide) (by decide)
  exact fun j low p q ↦ (g j (by omega) p q).trans (h j low p q)

theorem Frame.size (h : Frame m n) (l : 40 ≤ m 30) : n 30 = m 30 :=
  h 30 (by omega) (by decide) (by decide)

theorem Writes.frame (h : Writes m n r) : Frame m n := fun j l _ _ ↦ h.low j l

private theorem Model.change (h : Model d w m s) (f : Frame m n)
    (mem : ∀ x, n (m 30+2*x) = m (m 30+2*x)) : Model d w n s := by
  have lo := h.start
  have b := f.size lo
  have c := f 31 (by omega) (by decide) (by decide)
  have keep (r t : ℕ) (l : Stored m d r t) : Stored n d r t := by
    unfold Stored
    rw [b,c]
    exact ⟨l.1,fun j hj ↦ (mem _).trans (l.2 j hj)⟩
  refine ⟨⟨(f 2 (by omega) (by decide) (by decide)).trans h.unit,by rwa [b],
    by rw [c]; exact h.large,by rw [b,c]; exact h.small⟩,?_,by rw [c]; exact h.fit,
    fun r ↦ keep _ _ (h.regs r),fun a ↦ keep _ _ (h.lengths a),
    fun a k e ↦ keep _ _ (h.entries a k e)⟩
  unfold Table
  rw [b,c]
  exact fun u v hu hv ↦ (mem _).trans (h.lookup u v hu hv)

theorem Model.clean (h : Model d w m s) (g : Clean m n k) : Model d w n s :=
  h.change (fun _ low _ _ ↦ g.low low) g.live

theorem Model.control (h : Model d w m s) (hr : r = 23 ∨ r = 24) (z : ℕ) :
    Model d w (update m r z) s := by
  have := h.start
  exact h.change (fun j _ p q ↦ Function.update_of_ne (by omega) _ _)
    (fun j ↦ Function.update_of_ne (by omega) _ _)

theorem Model.assign (h : Model d w m s) (g : Writes m n (reg r))
    (new : Stored n d (reg r) z) : Model d w n (s.setReg r z) := by
  have valid := h.toWorkspace
  refine ⟨g.keep valid,g.table valid h.lookup,by rw [(g.base valid).2]; exact h.fit,
    fun t ↦ ?_,fun a ↦ g.save valid (by unfold len reg; omega) (h.lengths a),
    fun a k l ↦ g.save valid (by unfold cell reg; omega) (h.entries a k l)⟩
  by_cases eq : t = r
  · subst t
    rwa [State.setReg_regs_self]
  rw [State.setReg_regs_ne _ _ eq]
  exact g.save valid (by unfold reg; omega) (h.regs t)

theorem Model.write (h : Model d w m s) (g : Writes m n (cell a k))
    (new : Stored n d (cell a k) z) : Model d w n (s.writeArr a k z) := by
  have valid := h.toWorkspace
  refine ⟨g.keep valid,g.table valid h.lookup,by rw [(g.base valid).2]; exact h.fit,
    fun t ↦ g.save valid (by unfold reg cell; omega) (h.regs t),?_,?_⟩
  · intro b
    rw [State.writeArr_arrs_length]
    exact g.save valid (by unfold len cell; omega) (h.lengths b)
  intro b j
  by_cases eq : b = a
  · subst b
    rw [State.writeArr_arrs_self]
    intro l
    rw [List.getElem_set]
    split
    · next eq => subst j; exact new
    next ne =>
      exact g.save valid (fun e ↦ by obtain ⟨_,he⟩ := cell_inj e; omega) (h.entries _ _ _)
  rw [State.writeArr_arrs_ne _ _ _ eq]
  exact fun l ↦ g.save valid (fun e ↦ eq (cell_inj e).1) (h.entries b j l)

end

/-- Compile the two possible writes by quantifying once over all
successful evaluations, rather than choosing code after seeing a state. -/
structure Sample (d : ℕ) where
  width : ℕ
  memory : ℕ → ℕ
  state : State
  valid : Model d width memory state

structure Reading (d : ℕ) (e : GraphMinor.Compute.Expr) extends Sample d where
  value : ℕ
  read : e.eval width state = some value

private structure Writing (d : ℕ) (e f : GraphMinor.Compute.Expr) extends Reading d f where
  index : ℕ
  addr : e.eval width state = some index

section

variable {d : ℕ} {e f : GraphMinor.Compute.Expr}

def Reading.inputs (d : ℕ) (e : GraphMinor.Compute.Expr) : Inputs (Reading d e) :=
  ⟨fun i ↦ i.memory,fun i ↦ i.valid.toWorkspace⟩

theorem Reading.code (d : ℕ) (e : GraphMinor.Compute.Expr) (r : ℕ) :
    ∃ (p : ruralDivisions_aux_fragment) (k : ℕ),
    ∀ w m s v B, Model d w m s → e.eval w s = some v → m 30 ^ k ≤ B →
    ∃ n, ruralDivisions_aux_effect p B m p.length n ∧ Writes m n r ∧ Stored n d r v := by
  let F := Reading.inputs d e
  have view := F.view (w := fun i ↦ i.width) (s := fun i ↦ i.state) (d := d) (fun i ↦ i.valid)
  have ready := view.expression e (fun i ↦ i.read)
  obtain ⟨p,k,run⟩ := F.write (y := fun i : Reading d e ↦ i.value) d (F.number r)
    (fun j ↦ ready j)
    (fun i ↦ (GraphMinor.Compute.Expr.eval_lt i.read).trans_le i.valid.fit)
  exact ⟨p,k,fun w m s v B h ok ↦ run ⟨⟨w,m,s,h⟩,v,ok⟩ B⟩

theorem Writing.code (d : ℕ) (a : ℕ) (e f : GraphMinor.Compute.Expr) :
    ∃ (p : ruralDivisions_aux_fragment) (k : ℕ),
    ∀ w m s i v B, Model d w m s → e.eval w s = some i → f.eval w s = some v → m 30 ^ k ≤ B →
    ∃ n, ruralDivisions_aux_effect p B m p.length n ∧ Writes m n (cell a i) ∧
      Stored n d (cell a i) v := by
  let F : Inputs (Writing d e f) := ⟨fun i ↦ i.memory,fun i ↦ i.valid.toWorkspace⟩
  have view := F.view (w := fun i ↦ i.width) (s := fun i ↦ i.state) (d := d) (fun i ↦ i.valid)
  have val := view.expression f (fun i ↦ i.read)
  have addr := view.expression e (fun i ↦ i.addr)
  obtain ⟨p,k,run⟩ := F.write (y := fun i : Writing d e f ↦ i.value) d
    (Inputs.Ready.entry a addr.raw) (fun j ↦ val j)
    (fun i ↦ (GraphMinor.Compute.Expr.eval_lt i.read).trans_le i.valid.fit)
  exact ⟨p,k,fun w m s i v B h hi hv ↦ run ⟨⟨⟨w,m,s,h⟩,v,hv⟩,i,hi⟩ B⟩

end
end radix

namespace radix

open GraphMinor.Compute
open Function (update)
open ruralDivisions_aux_expr (lit peek)

section

variable {m n : ℕ → ℕ} {r z d a t : ℕ}

theorem controlFrame (m : ℕ → ℕ) (hr : r = 23 ∨ r = 24) (v : ℕ) :
    Frame m (update m r v) := fun _ _ _ _ ↦ Function.update_of_ne (by omega) _ _

/-- The quotient with index zero is the unshifted word. -/
theorem Stored.raw (h : Stored m d r z) (pos : 0 < d) :
    m (m 30+2*key r 0) = z := by simpa using h.2 0 pos

theorem Workspace.capacity (h : Workspace m) {B e k : ℕ}
    (room : m 30 ^ e ≤ B) (le : k ≤ e) : m 30 ^ k ≤ B :=
  (Nat.pow_le_pow_right (lt_of_lt_of_le (by decide : 0 < 40) h.start) le).trans room

theorem Workspace.room (h : Workspace m) {B e : ℕ}
    (room : m 30 ^ e ≤ B) (le : 1 ≤ e) : m 30 ≤ B := by simpa using h.capacity room le

theorem Workspace.changed (h : Workspace m) (f : Frame m n) : Workspace n := by
  have lo := h.start
  have b := f.size lo
  have c := f 31 (by omega) (by decide) (by decide)
  exact ⟨(f 2 (by omega) (by decide) (by decide)).trans h.unit,by rwa [b],
    by rw [c]; exact h.large,by rw [b,c]; exact h.small⟩

/-- During allocation the new length is already installed. The first k
cells have been initialized and all other array names are protected. -/
structure Clearing (m n : ℕ → ℕ) (a d k : ℕ) : Prop where
  frame : Frame m n
  count : n 24 = m 24
  other : ∀ x, (∀ j l, x ≠ key (cell a j) l) → n (m 30+2*x) = m (m 30+2*x)
  zeros : ∀ j < k, Stored n d (cell a j) 0

private theorem Clearing.index (h : Clearing m n a d t) (w : Workspace m) (z : ℕ) :
    Clearing m (update n 23 z) a d t := by
  have lo := w.start
  have low := (w.changed h.frame).start
  refine ⟨h.frame.trans (controlFrame _ (.inl rfl) z) lo,
    (Function.update_of_ne (by decide : 24 ≠ 23) _ _).trans h.count,?_,?_⟩
  · intro x hx
    exact (Function.update_of_ne (by omega : m 30+2*x ≠ 23) _ _).trans (h.other x hx)
  intro j hj
  unfold Stored
  rw [Function.update_of_ne (by decide : 31 ≠ 23),Function.update_of_ne (by decide : 30 ≠ 23)]
  exact ⟨(h.zeros j hj).1,fun k hk ↦
    (Function.update_of_ne (by omega : n 30+2*key (cell a j) k ≠ 23) _ _).trans
      ((h.zeros j hj).2 k hk)⟩

private theorem Clearing.next {v : ℕ → ℕ} (h : Clearing m n a d t) (w : Workspace m)
    (change : Writes n v (cell a t)) (s : Stored v d (cell a t) 0) :
    Clearing m v a d (t+1) := by
  have live := w.changed h.frame
  have low := live.start
  refine ⟨h.frame.trans change.frame w.start,(change.low 24 (by omega)).trans h.count,?_,?_⟩
  · intro x hx
    have eq := change.live x (hx t)
    rw [h.frame.size w.start] at eq
    exact eq.trans (h.other x hx)
  intro j hj
  rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with lt|rfl
  · exact change.save live (fun eq ↦ lt.ne (cell_inj eq).2) (h.zeros j lt)
  exact s

theorem Clearing.save (h : Clearing m n a d t) (w : Workspace m)
    (ne : ∀ j, r ≠ cell a j) (s : Stored m d r z) : Stored n d r z := by
  have lo := w.start
  unfold Stored
  rw [h.frame.size lo,h.frame 31 (by omega) (by decide) (by decide)]
  exact ⟨s.1,fun k hk ↦ (h.other _ (fun j _ e ↦ ne j (key_inj e).1)).trans (s.2 k hk)⟩

theorem Clearing.table (h : Clearing m n a d t) (w : Workspace m) (l : Table m) :
    Table n := by
  have lo := w.start
  unfold Table
  rw [h.frame.size lo,h.frame 31 (by omega) (by decide) (by decide)]
  exact fun u v hu hv ↦ (h.other _ (by intros; unfold key rowKey; omega)).trans (l _ _ hu hv)

private theorem clearCode (a d : ℕ) :
    ∃ (p : ruralDivisions_aux_fragment) (e : ℕ), ∀ m B, Workspace m → m 23 ≤ m 30 ^ d →
    m 30 ^ e ≤ B → ∃ n, ruralDivisions_aux_effect p B m p.length n ∧
      Writes m n (cell a (m 23)) ∧ Stored n d (cell a (m 23)) 0 := by
  let T := {m : ℕ → ℕ // Workspace m ∧ m 23 ≤ m 30 ^ d}
  let F : Inputs T := ⟨Subtype.val,fun i ↦ i.property.1⟩
  have idx : F.Ready (fun i ↦ i.val 23) := .load (a := 23) ⟨d,fun i ↦ i.property.2⟩
    (by decide) (by decide) (fun i ↦ rfl)
  obtain ⟨p,e,go⟩ := F.write (y := fun _ ↦ 0) d (idx.entry a)
    (fun j ↦ by simpa using F.number 0)
    (fun i ↦ pow_pos (lt_of_lt_of_le (by decide : 0 < 2) (F.valid i).large) _)
  exact ⟨p,e,fun m B h b ↦ go ⟨m,h,b⟩ B⟩

theorem clearArray (a d : ℕ) :
    ∃ (q : ruralDivisions_aux_fragment) (c k : ℕ), ∀ m B, Workspace m →
    m 24 ≤ m 30 ^ d → m 30 ^ k ≤ B →
    ∃ n, ruralDivisions_aux_effect q B m (c*(m 24+1)) n ∧ Clearing m n a d (m 24) := by
  obtain ⟨p,e,step⟩ := clearCode a d
  refine ⟨ruralDivisions_aux_forEach 24 p,ruralDivisions_aux_forCost 24 1 p.length,e+d+1,?_⟩
  intro m B w len room
  let I := fun j n ↦ Clearing m n a d j
  have cap := w.room room (by omega)
  have := w.start
  have beginClearing : I 0 m := ⟨Frame.refl _,rfl,fun _ _ ↦ rfl,by simp⟩
  have facts {j v} (h : I j v) : v 2 = 1 ∧ v 24 = m 24 :=
    ⟨(w.changed h.frame).unit,h.count⟩
  have body (j : Fin (m 24)) (v : ℕ → ℕ) (h : I j.val v) (index : v 23 = j.val) :
      ∃ n, ruralDivisions_aux_effect p B v p.length n ∧ n 23 = j.val ∧ I (j.val+1) n := by
    have valid := w.changed h.frame
    have lo := valid.start
    obtain ⟨n,go,change,s⟩ := step v B valid
      (by rw [h.frame.size w.start,index]; exact j.isLt.le.trans len)
      (by rw [h.frame.size w.start]; exact w.capacity room (by omega))
    rw [index] at change s
    exact ⟨n,go,(change.low _ (by omega)).trans index,h.next w change s⟩
  obtain ⟨n,run,done⟩ := ruralDivisions_aux_effect.forEach (B := B) (r := 24) I (by omega) (by decide)
    (len.trans (w.capacity room (by omega))) beginClearing facts
    (fun h z ↦ Clearing.index h w z) body
  exact ⟨n,run.mono (ruralDivisions_aux_forBound (Nat.le_succ _) (Nat.succ_pos _)),done⟩

end
end radix
end ruralDivisions_aux_instance
end Disk
end GroupOptimization.DeltaModularIP
end
