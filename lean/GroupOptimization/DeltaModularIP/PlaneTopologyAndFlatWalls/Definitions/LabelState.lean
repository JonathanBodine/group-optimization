import GroupOptimization.DeltaModularIP.PlaneTopologyAndFlatWalls.Definitions.WhileLT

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

open ruralDivisions_aux_expr (lit peek)
local infixl:65 " +ᵣ " => ruralDivisions_aux_expr.bin ruralDivisions_aux_alu.add
local infixl:65 " -ᵣ " => ruralDivisions_aux_expr.bin ruralDivisions_aux_alu.sub
local infixl:70 " *ᵣ " => ruralDivisions_aux_expr.bin ruralDivisions_aux_alu.mul

private def sweepTests : tests where
  target := lit 0
  forward := lit 0
  residual := peek (peek (lit 32) +ᵣ peek (lit 27))

def sweepCode := (clearMarks.seq loadSource).seq (findRoute false sweepTests)

def sweepTime (u m : ℕ) :=
  clearTime u + loadSource.length + searchTime false sweepTests u m

structure sweepInput (i : ruralDivisions_aux_instance) (B : ℕ)
    (m : ℕ → ℕ) (Z : Set (Fin i.u)) : Prop where
  data : i.tables B m
  stackBase : m 30 = i.limit
  markBase : m 31 = i.marks i.limit
  retainedBase : m 32 = i.flags
  retained : i.status m i.flags Z
  room : i.flags+i.u ≤ B

variable {i : ruralDivisions_aux_instance} {B : ℕ} {m n : ℕ → ℕ} {Z : Set (Fin i.u)}

private theorem scanning.sweepInput (h : i.scanning B i.u m) :
    i.sweepInput B m (i.coreAt i.u) := by
  have bound := (i.rimLow i.u).trans h.room
  exact ⟨h.data,h.stackBase,h.markBase,h.retainedBase,h.retained,
    le_trans (Nat.le_add_right i.rim (2*i.u)) bound⟩

theorem sweepInput.keep (h : i.sweepInput B m Z)
    (same : i.fixed i.limit m n) : i.sweepInput B n Z := by
  have low : 49 ≤ i.limit := by unfold limit; omega
  have floor := i.flagsLow
  refine ⟨h.data.change (fun j hj ↦ same j (by omega) (by omega)),?_,?_,?_,?_,h.room⟩
  · exact (same 30 (by decide) (.inl (by omega))).trans h.stackBase
  · exact (same 31 (by decide) (.inl (by omega))).trans h.markBase
  · exact (same 32 (by decide) (.inl (by omega))).trans h.retainedBase
  exact fun x ↦ (same _ (.inr (by omega)) (.inr (Nat.le_add_right i.flags x.val))).trans
    (h.retained x)

private theorem sweepInput.setup (h : i.sweepInput B m Z) :
    i.setup B i.limit m false sweepTests (i.travel Z) (fun _ _ ↦ 0) ∅ := by
  refine ⟨h.data,le_rfl,(Nat.le_add_right i.flags i.u).trans h.room,h.stackBase,h.markBase,?_,?_⟩
  · intro v _ x _ _
    rw [if_neg (Set.notMem_empty _)]
    exact .lit (by decide) (Nat.zero_le _)
  intro v same x y _ _ site edge
  have low : 49 ≤ i.limit := by unfold limit; omega
  have floor := i.flagsLow
  have room := h.room
  have q := h.keep same
  refine ⟨0,if y ∈ Z then 0 else 1,.lit (by decide) (Nat.zero_le _),
    .peek (.plus (.peek (.lit (by decide) (by omega)) (by decide) q.retainedBase)
      (.peek (.lit (by decide) (by omega)) (by decide) site) (by omega))
        (.inr (by omega)) (q.retained y),?_⟩
  have proj : (i.arrive false x y).1 = y := rfl
  by_cases hy : y ∈ Z <;> simp [travel,proj,hy,edge]

/-- One search suffices for all incidences with the current source.
It uses the same stack and cursors as the split-vertex searches. -/
theorem sweepInput.fullSweep (h : i.sweepInput B m Z)
    (z : Fin i.u) (src : m 35 = z.val) :
    ∃ n, ruralDivisions_aux_effect sweepCode B m (sweepTime i.u i.m) n ∧
      i.fixed i.limit m n ∧
      i.marked i.limit n (ruralDivisions_aux_reach (i.neighbors false) (i.travel Z) (z,false)) := by
  have lo : 49 ≤ i.limit := by unfold limit; omega
  have room : i.past i.limit ≤ B := (Nat.le_add_right i.flags i.u).trans h.room
  obtain ⟨p,clear,same,empty⟩ := h.data.clearMarks le_rfl room h.markBase
  obtain ⟨q,load,held,site,side,keep⟩ := (h.keep same).data.loadSource i.limit
  have fixedQ := same.trans held
  have clean : i.marked i.limit q ∅ :=
    empty.keep (fun j hj _ ↦ keep j (by unfold marks at hj; omega))
  have origin : q 27 = z.val :=
    site.trans ((same 35 (by decide) (.inl (by omega))).trans src)
  obtain ⟨v,run,fixedV,state⟩ := (h.keep fixedQ).setup.findRoute (z,false) origin side clean
  exact ⟨v,(clear.seq load).seq run,fixedQ.trans fixedV,state.visited⟩

theorem sweepInput.run (h : i.sweepInput B m Z)
    (z : Fin i.u) (src : m 35 = z.val) :
    ∃ n, ruralDivisions_aux_effect sweepCode B m (sweepTime i.u i.m) n ∧
      i.fixed i.limit m n ∧
      ∀ y : Fin i.u, n (i.marks i.limit+2*y.val) = if y ∈ i.sweep Z z then 1 else 0 := by
  obtain ⟨v,run,held,bits⟩ := h.fullSweep z src
  exact ⟨v,run,held,fun y ↦ bits (y,false)⟩

/-- At the exit of a search the two edge ends can be tested directly. -/
def endpointExpr (b : Bool) :=
  peek (lit (ruralDivisions_aux_column b) +ᵣ lit 5 *ᵣ peek (lit 23))

private def hitExpr (b : Bool) :=
  peek (peek (lit 31) +ᵣ lit 2 *ᵣ endpointExpr b)

def labelExpr :=
  (lit 1 -ᵣ peek (peek (lit 32) +ᵣ peek (lit 35))) -ᵣ
    ((lit 1 -ᵣ hitExpr false) -ᵣ hitExpr true)

theorem tables.endpointExpr (h : i.tables B m) (b : Bool)
    {s : ℕ} (hs : s ≤ 19) {e : Fin i.m} (pos : m 23 = e.val) :
    ruralDivisions_aux_expr.read B m s (ruralDivisions_aux_instance.endpointExpr b)
      (i.endpoint b e).val := by
  have room := h.room
  unfold limit at room
  have := ruralDivisions_aux_columnRange b e
  exact .peek (.plus (.lit (by omega) (by omega))
    (.times (.lit (by omega) (by omega))
      (.peek (.lit (by omega) (by omega)) (by decide) pos) (by omega)) (by omega))
    (.inr (by omega)) (h.entry b e)

private theorem sweepInput.hit (h : i.sweepInput B m Z) {z : Fin i.u}
    (bits : ∀ y : Fin i.u, m (i.marks i.limit+2*y.val) = if y ∈ i.sweep Z z then 1 else 0)
    (b : Bool) {s : ℕ} (hs : s ≤ 17) {e : Fin i.m} (pos : m 23 = e.val) :
    ruralDivisions_aux_expr.read B m s (hitExpr b)
      (if i.endpoint b e ∈ i.sweep Z z then 1 else 0) := by
  have room := h.room
  have low : 49 ≤ i.limit := by unfold limit; omega
  have endM : i.flags = i.marks i.limit+2*i.u := rfl
  have beginM : i.limit ≤ i.marks i.limit := Nat.le_add_right ..
  have := (i.endpoint b e).isLt
  exact .peek (.plus (.peek (.lit (by omega) (by omega)) (by decide) h.markBase)
    (.times (.lit (by omega) (by omega)) (h.data.endpointExpr b (by omega) pos)
      (by omega)) (by omega)) (.inr (by omega)) (bits _)

theorem sweepInput.label (h : i.sweepInput B m Z) {z : Fin i.u}
    (bits : ∀ y : Fin i.u, m (i.marks i.limit+2*y.val) = if y ∈ i.sweep Z z then 1 else 0)
    (src : m 35 = z.val) {e : Fin i.m} (pos : m 23 = e.val)
    (small : Small i.graph.tail i.graph.head Set.univ Set.univ Z)
    {t : Fin i.m → Set (Fin i.u)}
    (col : ruralDivisions_aux_Coloring i.graph.tail i.graph.head Set.univ Set.univ Z t)
    {s : ℕ} (hs : s ≤ 15) :
    ruralDivisions_aux_expr.read B m s labelExpr (if z ∈ t e then 1 else 0) := by
  have low : 49 ≤ i.limit := by unfold limit; omega
  have floor := i.flagsLow
  have room := h.room
  have eq : (if z ∈ t e then 1 else 0 : ℕ) =
      (1-(if z ∈ Z then 0 else 1)) -
      ((1-(if i.endpoint false e ∈ i.sweep Z z then 1 else 0)) -
        (if i.endpoint true e ∈ i.sweep Z z then 1 else 0)) := by
    by_cases hz : z ∈ Z
    · rw [sweepLabel col hz]
      by_cases l : i.graph.tail e ∈ i.sweep Z z <;>
        by_cases r : i.graph.head e ∈ i.sweep Z z <;> simp [endpoint,hz,l,r]
    have sub := (col.data small (show t e ∈ t '' Set.univ from ⟨e,trivial,rfl⟩)).1
    simp [hz,show z ∉ t e from fun a ↦ hz (sub a)]
  rw [eq]
  refine .minus (.minus (.lit (by omega) (by omega))
    (.peek (.plus (.peek (.lit (by omega) (by omega)) (by decide) h.retainedBase)
      (.peek (.lit (by omega) (by omega)) (by decide) src) (by omega))
      (.inr (by omega)) (h.retained z)) (by omega))
    (.minus (.minus (.lit (by omega) (by omega)) (h.hit bits false (by omega) pos) (by omega))
      (h.hit bits true (by omega) pos) (by omega)) (by omega)

end ruralDivisions_aux_instance

section

variable {u : ℕ}

/-- A flap label has at most three entries. Give its increasing list
a unique index in the interval from zero to (u+1)^3 - 1. The last
entry is the least significant digit and zero denotes the empty list. -/
def ruralDivisions_aux_labelNumber : List (Fin u) → ℕ
  | [] => 0
  | x::xs => ruralDivisions_aux_labelNumber xs * (u+1) + (x.val+1)

private theorem ruralDivisions_aux_labelNumber.bound (l : List (Fin u)) :
    ruralDivisions_aux_labelNumber l < (u+1)^l.length := by
  induction l with
  | nil => simp [ruralDivisions_aux_labelNumber]
  | cons x xs ih =>
    rw [ruralDivisions_aux_labelNumber,List.length_cons,pow_succ]
    have h := Nat.mul_le_mul_right (u+1) ih
    rw [Nat.succ_mul] at h
    omega

def ruralDivisions_aux_digits (S : Set (Fin u)) (k : ℕ) :=
  (((List.finRange u).take k).filter (fun x ↦ decide (x ∈ S))).reverse

def ruralDivisions_aux_indexAt (S : Set (Fin u)) (k : ℕ) :=
  ruralDivisions_aux_labelNumber (ruralDivisions_aux_digits S k)

private theorem ruralDivisions_aux_indexAt.zero (S : Set (Fin u)) :
    ruralDivisions_aux_indexAt S 0 = 0 := by
  simp [ruralDivisions_aux_indexAt,ruralDivisions_aux_digits,ruralDivisions_aux_labelNumber]

private theorem ruralDivisions_aux_indexAt.next (S : Set (Fin u)) (x : Fin u) :
    ruralDivisions_aux_indexAt S (x.val+1) = if x ∈ S then
      ruralDivisions_aux_indexAt S x.val * (u+1) + (x.val+1)
      else ruralDivisions_aux_indexAt S x.val := by
  unfold ruralDivisions_aux_indexAt ruralDivisions_aux_digits
  rw [List.take_succ_eq_append_getElem (by simpa using x.isLt),List.filter_append]
  by_cases hx : x ∈ S <;> simp [hx,ruralDivisions_aux_labelNumber]

theorem ruralDivisions_aux_indexAt.bound {S : Set (Fin u)} (small : S.ncard ≤ 3)
    (k : ℕ) : ruralDivisions_aux_indexAt S k < (u+1)^3 := by
  have uniq : (ruralDivisions_aux_digits S k).Nodup :=
    List.nodup_reverse.mpr (((List.nodup_finRange u).take).filter _)
  have sub : (↑(ruralDivisions_aux_digits S k).toFinset : Set (Fin u)) ⊆ S := by
    intro x hx
    simp only [Finset.mem_coe,List.mem_toFinset,ruralDivisions_aux_digits,
      List.mem_reverse,List.mem_filter,decide_eq_true_eq] at hx
    exact hx.2
  have len := (Set.ncard_le_ncard sub).trans small
  rw [Set.ncard_coe_finset,List.toFinset_card_of_nodup uniq] at len
  exact lt_of_lt_of_le (ruralDivisions_aux_labelNumber.bound _)
    (Nat.pow_le_pow_right (Nat.succ_pos _) len)

end

namespace ruralDivisions_aux_instance

open Function (update)
open ruralDivisions_aux_expr (lit peek)
open ruralDivisions_aux_fragment (seq)
local infixl:65 " +ᵣ " => ruralDivisions_aux_expr.bin ruralDivisions_aux_alu.add
local infixl:70 " *ᵣ " => ruralDivisions_aux_expr.bin ruralDivisions_aux_alu.mul

def edgeLabels (i : ruralDivisions_aux_instance) :=
  ruralDivisions_aux_mark i.graph (List.finRange i.m) (i.coreAt i.u)

theorem coloring (i : ruralDivisions_aux_instance) :
    ruralDivisions_aux_Coloring i.graph.tail i.graph.head Set.univ Set.univ
      (i.coreAt i.u) i.edgeLabels :=
  ruralDivisions_aux_marks (by simp) i.graph _

theorem sizeLabel (i : ruralDivisions_aux_instance) (e : Fin i.m) :
    (i.edgeLabels e).ncard ≤ 3 :=
  (i.coloring.data (coreAt.properties i).2.1 ⟨e,trivial,rfl⟩).2.1

def labelAddr := peek (lit 34) +ᵣ peek (lit 23)

private def extendLabel :=
  ruralDivisions_aux_assign labelAddr
    (peek labelAddr *ᵣ (peek (lit 4) +ᵣ lit 1) +ᵣ (peek (lit 35) +ᵣ lit 1))

private def updateLabel := ruralDivisions_aux_select (lit 0) labelExpr extendLabel .empty

private def labelStep := seq updateLabel (ruralDivisions_aux_incr 23)

private def labelRow :=
  seq (ruralDivisions_aux_assign (lit 23) (lit 0))
    (ruralDivisions_aux_whileLT 23 6 labelStep)

private def labelRowTime (m : ℕ) :=
  (ruralDivisions_aux_assign (lit 23) (lit 0)).length +
    ruralDivisions_aux_selectTime (peek (lit 23)) (peek (lit 6)) (m*(labelStep.length+1))

variable {i : ruralDivisions_aux_instance} {B p : ℕ} {m : ℕ → ℕ}

/-- Append a digit exactly when the edge touches the marked component.
Even during the multiplication the index fits in the three-digit range. -/
private theorem sweepInput.labelStep (h : i.sweepInput B m (i.coreAt i.u))
    (lo : i.flags+i.u ≤ p) (hi : p+i.m ≤ B) (room : (i.u+1)^3 ≤ B)
    (base : m 34 = p) (z : Fin i.u) (src : m 35 = z.val)
    (bits : ∀ y : Fin i.u, m (i.marks i.limit+2*y.val) =
      if y ∈ i.sweep (i.coreAt i.u) z then 1 else 0)
    (e : Fin i.m) (pos : m 23 = e.val)
    (old : m (p+e.val) = ruralDivisions_aux_indexAt (i.edgeLabels e) z.val) :
    ∃ n, ruralDivisions_aux_effect ruralDivisions_aux_instance.labelStep B m
        ruralDivisions_aux_instance.labelStep.length n ∧ n 23 = e.val+1 ∧
      n (p+e.val) = ruralDivisions_aux_indexAt (i.edgeLabels e) (z.val+1) ∧
      ∀ j, j ≠ 23 → j ≠ p+e.val → n j = m j := by
  have low : 49 ≤ i.limit := by unfold limit; omega
  have floor := i.flagsLow
  let S := i.edgeLabels e
  have bit := h.label (s := 8) bits src pos (coreAt.properties i).2.1 i.coloring (by decide)
  have zero : ruralDivisions_aux_expr.read B m 7 (lit 0) 0 :=
    .lit (by decide) (Nat.zero_le _)
  have pick : ∃ v, ruralDivisions_aux_effect updateLabel B m updateLabel.length v ∧
      v (p+e.val) = ruralDivisions_aux_indexAt S (z.val+1) ∧
      ∀ j, j ≠ p+e.val → v j = m j := by
    rw [ruralDivisions_aux_indexAt.next]
    by_cases yes : z ∈ S
    · have mem : z ∈ i.edgeLabels e := yes
      rw [if_pos yes]
      rw [if_pos mem] at bit
      have bound := (ruralDivisions_aux_indexAt.bound (i.sizeLabel e) (z.val+1)).le.trans room
      rw [ruralDivisions_aux_indexAt.next,if_pos mem] at bound
      have addr (s) (hs : s ≤ 15) :
          ruralDivisions_aux_expr.read B m s labelAddr (p+e.val) :=
        .plus (.peek (.lit (by omega) (by omega)) (by decide) base)
          (.peek (.lit (by omega) (by omega)) (by decide) pos) (by omega)
      have write := ruralDivisions_aux_effect.assign h.data.unit (addr 7 (by decide))
        (.plus (.times (.peek (addr 8 (by decide)) (.inr (by omega)) old)
          (.plus (.peek (.lit (by decide) (by omega)) (by decide) h.data.vertices)
            (.lit (by decide) (by omega)) (by omega)) (by omega))
          (.plus (.peek (.lit (by decide) (by omega)) (by decide) src)
            (.lit (by decide) (by omega)) (by omega)) bound)
      exact ⟨_,.left h.data.unit zero bit (by decide) write,Function.update_self ..,
        fun _ ne ↦ Function.update_of_ne ne _ _⟩
    have miss : z ∉ i.edgeLabels e := yes
    rw [if_neg yes]
    rw [if_neg miss] at bit
    exact ⟨m,.right h.data.unit zero bit le_rfl .empty h.data.unit,old,fun _ _ ↦ rfl⟩
  obtain ⟨v,run,atE,keep⟩ := pick
  have inc := ruralDivisions_aux_effect.incr (a := 23) (B := B)
    ((keep 2 (by omega)).trans h.data.unit) (by decide) (by omega)
    ((keep 23 (by omega)).trans pos) (by omega)
  refine ⟨_,run.seq inc,Function.update_self ..,?_,?_⟩
  · exact (Function.update_of_ne (by omega) _ v).trans atE
  exact fun j hj ne ↦ (Function.update_of_ne hj _ v).trans (keep j ne)

private theorem sweepInput.row (h : i.sweepInput B m (i.coreAt i.u))
    (lo : i.flags+i.u ≤ p) (hi : p+i.m ≤ B) (room : (i.u+1)^3 ≤ B)
    (base : m 34 = p) (z : Fin i.u) (src : m 35 = z.val)
    (bits : ∀ y : Fin i.u, m (i.marks i.limit+2*y.val) =
      if y ∈ i.sweep (i.coreAt i.u) z then 1 else 0)
    (old : ∀ e : Fin i.m, m (p+e.val) = ruralDivisions_aux_indexAt (i.edgeLabels e) z.val) :
    ∃ n, ruralDivisions_aux_effect labelRow B m (labelRowTime i.m) n ∧
      (∀ e : Fin i.m, n (p+e.val) = ruralDivisions_aux_indexAt (i.edgeLabels e) (z.val+1)) ∧
      ∀ j, j ≠ 23 → j < p ∨ p+i.m ≤ j → n j = m j := by
  have low : 49 ≤ i.limit := by unfold limit; omega
  have floor := i.flagsLow
  have first : i.limit ≤ i.marks i.limit := Nat.le_add_right ..
  have last : i.marks i.limit + 2*i.u = i.flags := rfl
  let I (k : ℕ) (v : ℕ → ℕ) := v 23 = k ∧
    (∀ e : Fin i.m, e.val < k →
      v (p+e.val) = ruralDivisions_aux_indexAt (i.edgeLabels e) (z.val+1)) ∧
    ∀ j, j ≠ 23 → j < p ∨ p+k ≤ j → v j = m j
  let v₀ := update m 23 0
  have init := ruralDivisions_aux_effect.assign h.data.unit (.lit (by decide) (show 23 ≤ B by omega))
    (.lit (by decide) (Nat.zero_le _))
  have zero : I 0 v₀ :=
    ⟨Function.update_self ..,fun _ hk ↦ (Nat.not_lt_zero _ hk).elim,
      fun _ ne _ ↦ Function.update_of_ne ne _ _⟩
  have test (k) (_ : k ≤ i.m) (v) (hv : I k v) : v 23 < v 6 ↔ k < i.m := by
    rw [hv.1,hv.2.2 6 (by decide) (.inl (by omega)),h.data.edges]
  have body (k) (hk : k < i.m) (v) (hv : I k v) :
      ∃ w, ruralDivisions_aux_effect ruralDivisions_aux_instance.labelStep B v
        ruralDivisions_aux_instance.labelStep.length w ∧ I (k+1) w := by
    let e : Fin i.m := ⟨k,hk⟩
    have eq : e.val = k := rfl
    have keep (j) (ne : j ≠ 23) (hj : j < p) := hv.2.2 j ne (.inl hj)
    have H : i.sweepInput B v (i.coreAt i.u) :=
      ⟨h.data.change (fun j hj ↦ keep j (by omega) (by omega)),
        (keep 30 (by decide) (by omega)).trans h.stackBase,
        (keep 31 (by decide) (by omega)).trans h.markBase,
        (keep 32 (by decide) (by omega)).trans h.retainedBase,
        fun x ↦ (keep _ (by omega) (by omega)).trans (h.retained x),h.room⟩
    obtain ⟨w,run,cursor,new,hold⟩ := H.labelStep lo hi room
      ((keep 34 (by decide) (by omega)).trans base) z
      ((keep 35 (by decide) (by omega)).trans src)
      (fun y ↦ (keep _ (by omega) (by omega)).trans (bits y)) e hv.1
      ((hv.2.2 (p+k) (by omega) (.inr le_rfl)).trans (old e))
    refine ⟨w,run,cursor,?_,?_⟩
    · intro f hf
      by_cases same : f = e
      · subst f; exact new
      have ne : f.val ≠ e.val := fun r ↦ same (Fin.ext r)
      exact (hold _ (by omega) (by omega)).trans (hv.2.1 f (by omega))
    exact fun j ne off ↦ (hold j ne (by omega)).trans (hv.2.2 j ne (by omega))
  obtain ⟨n,run,_,labels,keep⟩ := ruralDivisions_aux_effect.whileLT
    (x := 23) (y := 6) (B := B) (I := I) (by decide) (by decide) (by omega) (by omega)
    (show v₀ 2 = 1 by simp [v₀,h.data.unit]) i.m zero test body
  exact ⟨n,init.seq run,fun e ↦ labels e e.isLt,keep⟩

end ruralDivisions_aux_instance

namespace ruralDivisions_aux_instance

open Function (update)
open ruralDivisions_aux_expr (lit peek)
open ruralDivisions_aux_fragment (seq)

private def labelRound := seq (seq sweepCode labelRow) (ruralDivisions_aux_incr 35)

def paintLabels :=
  seq (ruralDivisions_aux_assign (lit 35) (lit 0))
    (ruralDivisions_aux_whileLT 35 4 labelRound)

def paintTime (u m : ℕ) :=
  (ruralDivisions_aux_assign (lit 35) (lit 0)).length +
    ruralDivisions_aux_selectTime (peek (lit 35)) (peek (lit 4))
      (u*(sweepTime u m+labelRowTime m+(ruralDivisions_aux_incr 35).length+1))

/-- The first k source searches have accounted for the first k columns
of the incidence relation between edges and core vertices. -/
structure labelState (i : ruralDivisions_aux_instance) (B p k : ℕ)
    (m : ℕ → ℕ) : Prop where
  input : i.sweepInput B m (i.coreAt i.u)
  base : m 34 = p
  src : m 35 = k
  low : i.rim + 2*i.u ≤ p
  high : p+i.m ≤ B
  room : (i.u+1)^3 ≤ B
  labels : ∀ e : Fin i.m, m (p+e.val) = ruralDivisions_aux_indexAt (i.edgeLabels e) k
  rimBase : m 33 = i.rim
  targets : ∀ x : i.node, m (i.rim+i.rank x) = if x ∈ i.terminals then 1 else 0
  fresh : ∀ j, p+i.m ≤ j → m j = 0

variable {i : ruralDivisions_aux_instance} {B p k : ℕ} {m : ℕ → ℕ}

private theorem labelState.advance (h : i.labelState B p k m) (hk : k < i.u) :
    ∃ n, ruralDivisions_aux_effect labelRound B m
      (sweepTime i.u i.m + labelRowTime i.m + (ruralDivisions_aux_incr 35).length) n ∧
      i.labelState B p (k+1) n := by
  let z : Fin i.u := ⟨k,hk⟩
  have lo : 49 ≤ i.limit := by unfold limit; omega
  have floor := i.flagsLow
  have pastEq : i.past i.limit = i.flags := rfl
  have rimEq : i.rim = i.flags+i.u := rfl
  have lower := h.low
  have upper := h.high
  obtain ⟨v,dfs,same,bits⟩ := h.input.run z h.src
  have stable := h.input.keep same
  have reg (j) (hj : 29 < j) (top : j < i.limit) := same j (.inr hj) (.inl top)
  have base := (reg 34 (by decide) (by omega)).trans h.base
  have src := (reg 35 (by decide) (by omega)).trans h.src
  obtain ⟨w,row,labels,keep⟩ := stable.row (by omega) upper h.room base z src bits
    (fun e ↦ (same _ (.inr (by omega)) (.inr (by omega))).trans (h.labels e))
  have sameW (j) (hj : j < 23 ∨ 29 < j) (off : j < i.limit ∨ i.flags ≤ j)
      (notLabel : j < p ∨ p+i.m ≤ j) : w j = m j :=
    (keep j (by omega) notLabel).trans (same j hj off)
  have unit := (sameW 2 (by decide) (by omega) (by omega)).trans h.input.data.unit
  have inc := ruralDivisions_aux_effect.incr (a := 35) (B := B) unit (by decide) (by omega)
    ((keep 35 (by decide) (by omega)).trans src) (by omega)
  let n := update w 35 (k+1)
  have held (j) (hj : j < 23 ∨ 29 < j ∧ j ≠ 35) (off : j < i.limit ∨ i.flags ≤ j)
      (notLabel : j < p ∨ p+i.m ≤ j) : n j = m j :=
    (Function.update_of_ne (by omega) _ w).trans (sameW j (by omega) off notLabel)
  have fixedReg (j) (hj : 29 < j) (endJ : j ≤ 34) :=
    held j (by omega) (by omega) (by omega)
  have ready : i.sweepInput B n (i.coreAt i.u) :=
    ⟨h.input.data.change (fun j hj ↦ held j (by omega) (by omega) (by omega)),
      (fixedReg _ (by decide) (by decide)).trans h.input.stackBase,
      (fixedReg _ (by decide) (by decide)).trans h.input.markBase,
      (fixedReg _ (by decide) (by decide)).trans h.input.retainedBase,
      fun x ↦ (held _ (by omega) (by omega) (by omega)).trans (h.input.retained x),h.input.room⟩
  refine ⟨n,(dfs.seq row).seq inc,ready,(fixedReg _ (by decide) (by decide)).trans h.base,
    Function.update_self ..,h.low,upper,h.room,?_,
    (fixedReg _ (by decide) (by decide)).trans h.rimBase,?_,?_⟩
  · exact fun e ↦ (Function.update_of_ne (by omega) _ w).trans (labels e)
  · intro x
    have := i.rankBound x
    exact (held _ (by omega) (by omega) (by omega)).trans (h.targets x)
  exact fun j hj ↦ (held j (by omega) (by omega) (.inr hj)).trans (h.fresh j hj)

private theorem labelState.finish (h : i.labelState B p 0 m) :
    ∃ n, ruralDivisions_aux_effect (ruralDivisions_aux_whileLT 35 4 labelRound) B m
      (ruralDivisions_aux_selectTime (peek (lit 35)) (peek (lit 4))
        (i.u*(sweepTime i.u i.m+labelRowTime i.m+(ruralDivisions_aux_incr 35).length+1))) n ∧
      i.labelState B p i.u n := by
  have room := h.input.data.room
  unfold limit at room
  apply ruralDivisions_aux_effect.whileLT (I := i.labelState B p)
    (x := 35) (y := 4) (by decide) (by decide) (by omega) (by omega)
    h.input.data.unit i.u h
  · intro j _ w state
    rw [state.src,state.input.data.vertices]
  exact fun j hj _ state ↦ state.advance hj

private theorem scanning.paint (h : i.scanning B i.u m) (space : i.counts i.u+i.m ≤ B)
    (room : (i.u+1)^3 ≤ B) :
    ∃ n, ruralDivisions_aux_effect paintLabels B m (paintTime i.u i.m) n ∧
      i.labelState B (i.counts i.u) i.u n := by
  let v := update m 35 0
  have lo : 49 ≤ i.limit := by unfold limit; omega
  have floor := i.flagsLow
  have bottom := i.rimLow i.u
  have rimEq : i.rim = i.flags+i.u := rfl
  have init := ruralDivisions_aux_effect.assign h.data.unit
    (.lit (by decide) (show 35 ≤ B by omega)) (.lit (by decide) (Nat.zero_le _))
  have keep (j) (ne : j ≠ 35) : v j = m j := Function.update_of_ne ne _ _
  have input : i.sweepInput B v (i.coreAt i.u) :=
    ⟨h.data.write (.inl (by decide)) _,(keep _ (by decide)).trans h.stackBase,
      (keep _ (by decide)).trans h.markBase,(keep _ (by decide)).trans h.retainedBase,
      fun x ↦ (keep _ (by omega)).trans (h.retained x),h.sweepInput.room⟩
  have start : i.labelState B (i.counts i.u) 0 v := by
    refine ⟨input,(keep _ (by decide)).trans h.flowBase,Function.update_self ..,
      bottom,space,room,?_,(keep _ (by decide)).trans h.rimBase,?_,?_⟩
    · intro e
      rw [keep _ (by omega),h.free _ (by omega),ruralDivisions_aux_indexAt.zero]
    · exact fun x ↦ (keep _ (by omega)).trans (h.targets x)
    exact fun j hj ↦ (keep _ (by omega)).trans (h.free j (by omega))
  obtain ⟨n,run,done⟩ := start.finish
  exact ⟨n,init.seq run,done⟩

end ruralDivisions_aux_instance

namespace ruralDivisions_aux_instance

theorem sweepParts.bound (u m : ℕ) (t : tests) :
    clearTime u ≤ clearTime 1*(m+u+1) ∧
    searchTime false t u m ≤ searchTime false t 1 1*(m+u+1) := by
  let n := m+u+1
  have c (k : ℕ) : k ≤ k*n := Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
  have v : u ≤ 1*n := by unfold n; omega
  have both : u+m ≤ (1+1)*n := by unfold n; omega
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
  have search : searchTime false t u m ≤ searchTime false t 1 1*n :=
    add (c _) (right _ (add (left 4 both) (c _)))
  exact ⟨reset,search⟩

theorem sweepTime.bound (u m : ℕ) :
    sweepTime u m ≤ sweepTime 1 1 * (m+u+1) := by
  obtain ⟨reset,search⟩ := sweepParts.bound u m sweepTests
  unfold sweepTime
  rw [Nat.add_mul,Nat.add_mul]
  exact Nat.add_le_add (Nat.add_le_add reset (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))) search

private theorem paintBound (u m : ℕ) :
    paintTime u m ≤ paintTime 1 1 * (u+1) * (m+u+1) := by
  let n := m+u+1
  let a := sweepTime 1 1 + labelRowTime 1 + (ruralDivisions_aux_incr 35).length+1
  have c (k : ℕ) : k ≤ k*n := Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
  have e : m ≤ 1*n := by unfold n; omega
  have add {x y a b : ℕ} (l : x ≤ a*n) (r : y ≤ b*n) : x+y ≤ (a+b)*n := by
    rw [Nat.add_mul]; exact Nat.add_le_add l r
  have right (k : ℕ) {x a : ℕ} (l : x ≤ a*n) : x*k ≤ a*k*n := by
    rw [Nat.mul_right_comm a k n]; exact Nat.mul_le_mul_right k l
  have sel (x y : ruralDivisions_aux_expr) {p q : ℕ} (l : p ≤ q*n) :
      ruralDivisions_aux_selectTime x y p ≤ ruralDivisions_aux_selectTime x y q * n :=
    add (c _) (add (c _) (add l (c _)))
  have sweep := sweepTime.bound u m
  have row : labelRowTime m ≤ labelRowTime 1*n := add (c _) (sel _ _ (right _ e))
  have cost : sweepTime u m + labelRowTime m + (ruralDivisions_aux_incr 35).length+1 ≤ a*n :=
    add (add (add sweep row) (c _)) (c _)
  have steps := Nat.mul_le_mul_left u cost
  rw [← Nat.mul_assoc,Nat.mul_comm u a] at steps
  have fixed (k : ℕ) : k ≤ k*(u+1)*n :=
    (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)).trans (c _)
  have sum {x y a b : ℕ} (l : x ≤ a*(u+1)*n) (r : y ≤ b*(u+1)*n) :
      x+y ≤ (a+b)*(u+1)*n := by
    rw [Nat.add_mul a b (u+1),Nat.add_mul]; exact Nat.add_le_add l r
  have work : u*(sweepTime u m+labelRowTime m+(ruralDivisions_aux_incr 35).length+1) ≤
      1*a*(u+1)*n := by
    rw [one_mul]
    exact steps.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left a (Nat.le_succ _)))
  exact sum (fixed _) (sum (fixed _) (sum (fixed _) (sum work (fixed _))))

variable {i : ruralDivisions_aux_instance} {B p k : ℕ} {m n : ℕ → ℕ}

private theorem labelState.agree (h : i.labelState B p k m)
    (same : ruralDivisions_aux_agree 7 m n) : i.labelState B p k n := by
  have low := i.flagsLow
  have base : 49 ≤ i.limit := by unfold limit; omega
  have eq : i.rim = i.flags+i.u := rfl
  have mid := h.low
  have reg (j) (hj : 23 ≤ j) : n j = m j := (same j (.inr hj)).symm
  have S := h.input
  have next : i.sweepInput B n (i.coreAt i.u) :=
    ⟨S.data.change (fun j hj ↦ (same j (by omega)).symm),
      (reg 30 (by decide)).trans S.stackBase,(reg 31 (by decide)).trans S.markBase,
      (reg 32 (by decide)).trans S.retainedBase,
      fun x ↦ (reg (i.flags+x.val) (by omega)).trans (S.retained x),S.room⟩
  exact ⟨next,(reg 34 (by decide)).trans h.base,(reg 35 (by decide)).trans h.src,
    h.low,h.high,h.room,fun e ↦ (reg (p+e.val) (by omega)).trans (h.labels e),
    (reg 33 (by decide)).trans h.rimBase,
    fun x ↦ (reg (i.rim+i.rank x) (by omega)).trans (h.targets x),
    fun j hj ↦ (reg j (by omega)).trans (h.fresh j hj)⟩

theorem scanning.runLabels (h : i.scanning B i.u m)
    (space : (i.u+i.m+2)^10 ≤ B) (bound : ∀ j, m j ≤ B) :
    ∃ n, ruralDivisions_aux_runs paintLabels B m (paintTime 1 1*(i.u+1)*(i.m+i.u+1)) n ∧
      (∀ j, n j ≤ B) ∧ i.labelState B (i.counts i.u) i.u n := by
  have room : (i.u+1)^3 ≤ B := (Nat.pow_le_pow_left (by omega : i.u+1 ≤ i.u+i.m+2) 3).trans
    ((Nat.pow_le_pow_right (by omega) (show 3 ≤ 10 by decide)).trans space)
  have cells : i.counts i.u + i.m ≤ B := by
    have lt : i.m ≤ (i.u+i.m+2)^9 :=
      le_trans (by omega : i.m ≤ i.u+i.m+2) (Nat.le_self_pow (by decide) _)
    have prod := Nat.mul_le_mul_left ((i.u+i.m+2)^9) (by omega : 2 ≤ i.u+i.m+2)
    rw [show 10 = 9+1 from rfl,pow_succ] at space
    have := i.countBound
    omega
  obtain ⟨v,run,done⟩ := h.paint cells room
  obtain ⟨n,steps,safe,same⟩ := run m bound (fun _ _ ↦ rfl)
  exact ⟨n,steps.mono (paintBound i.u i.m),safe,done.agree same⟩

end ruralDivisions_aux_instance

def ruralDivisions_aux_fromLabels
    (Q : ruralDivisions_aux_instance → (ℕ → ℕ) → Prop) : Prop :=
  ∃ (body : ruralDivisions_aux_fragment) (a b : ℕ), ∀ (i : ruralDivisions_aux_instance)
    (B : ℕ), (i.u+i.m+2)^b ≤ B → ∀ m, (∀ j, m j ≤ B) →
    i.labelState B (i.counts i.u) i.u m → ∃ n,
      ruralDivisions_aux_runs body B m (a * (i.u+1) * (i.m+i.u+1)) n ∧ Q i n

theorem ruralDivisions_aux_prepareLabels
    {Q : ruralDivisions_aux_instance → (ℕ → ℕ) → Prop}
    (algorithm : ruralDivisions_aux_fromLabels Q) :
    ∃ (body : ruralDivisions_aux_fragment) (a b : ℕ), ∀ (i : ruralDivisions_aux_instance)
      (B : ℕ), (i.u+i.m+2)^b ≤ B → ∀ m, (∀ j, m j ≤ B) → i.scanning B i.u m → ∃ n,
        ruralDivisions_aux_runs body B m (a * (i.u+1) * (i.m+i.u+1)) n ∧ Q i n := by
  obtain ⟨body,a,b,h⟩ := algorithm
  refine ⟨ruralDivisions_aux_instance.paintLabels.seq body,
    ruralDivisions_aux_instance.paintTime 1 1+a,max 10 b,?_⟩
  intro i B space m bound scan
  have cap (j) (le : j ≤ max 10 b) : (i.u+i.m+2)^j ≤ B :=
    (Nat.pow_le_pow_right (by omega) le).trans space
  obtain ⟨v,prep,safe,done⟩ := scan.runLabels (cap _ (le_max_left _ _)) bound
  obtain ⟨n,run,post⟩ := h i B (cap _ (le_max_right _ _)) v safe done
  refine ⟨n,(prep.seq run).mono ?_,post⟩
  rw [Nat.add_mul,Nat.add_mul]

section

open Function (update)
open ruralDivisions_aux_fragment (seq atom)

/-- The two long answer forms both start in a disjoint interval.
The loop copies positions five through the end. Its four working
cells are filled from the first four entries after the loop exits. -/
private def ruralDivisions_aux_beginCopy :=
  seq (atom (.sub 0 28 27)) (seq (atom (.add 1 2 2)) (seq (atom (.add 1 1 1))
    (atom (.add 3 27 1))))

private def ruralDivisions_aux_copyLeft :=
  seq (atom (.load 4 3)) (seq (atom (.add 3 3 2)) (seq (atom (.add 1 1 2))
    (atom (.store 1 4))))

private def ruralDivisions_aux_pointHead :=
  seq (atom (.sub 1 3 0)) (seq (atom (.add 3 1 2)) (seq (atom (.add 3 3 2))
    (seq (atom (.add 4 3 2)) (atom (.add 2 1 2)))))

private def ruralDivisions_aux_loadHead :=
  seq (atom (.load 1 1)) (seq (atom (.load 2 2)) (seq (atom (.load 3 3))
    (atom (.load 4 4))))

def ruralDivisions_aux_ship :=
  seq (seq ruralDivisions_aux_beginCopy (ruralDivisions_aux_copyLeft.againLT 1 0))
    (seq ruralDivisions_aux_pointHead ruralDivisions_aux_loadHead)

private structure ruralDivisions_aux_copying (B a : ℕ) (l : List ℕ) (k : ℕ)
    (m : ℕ → ℕ) : Prop where
  bound : ∀ j, m j ≤ B
  len : m 0 = l.length
  dst : m 1 = 4+k
  unit : m 2 = 1
  src : m 3 = a+(4+k)
  input : ∀ j : Fin l.length, m (a+j.val) = l.get j
  tail : ∀ j : Fin l.length, 4 ≤ j.val → j.val < 4+k → m (j.val+1) = l.get j

variable {B a k : ℕ} {l : List ℕ} {m : ℕ → ℕ}

private theorem ruralDivisions_aux_copyInitial (bound : ∀ j, m j ≤ B) (one : m 2 = 1)
    (source : m 27 = a) (endPos : m 28 = a+l.length) (sep : l.length < a) (long : 5 ≤ l.length)
    (src : ∀ j : Fin l.length, m (a+j.val) = l.get j) :
    ∃ v, ruralDivisions_aux_runs ruralDivisions_aux_beginCopy B m 4 v ∧
      ruralDivisions_aux_copying B a l 0 v := by
  have room := bound 28
  rw [endPos] at room
  have s := ruralDivisions_aux_runs.write (op := .sub 0 28 27) (j := 0) (v := l.length)
    bound (by omega) (fun _ ↦ by simp [GraphRAM.step,endPos,source])
  have b₁ := ruralDivisions_aux_boundedWrite (j := 0) (v := l.length) bound (by omega)
  have x := ruralDivisions_aux_runs.write (op := .add 1 2 2) (j := 1) (v := 2)
    b₁ (by omega) (fun _ ↦ by simp [GraphRAM.step,one])
  have b₂ := ruralDivisions_aux_boundedWrite (j := 1) (v := 2) b₁ (by omega)
  have y := ruralDivisions_aux_runs.write (op := .add 1 1 1) (j := 1) (v := 4)
    b₂ (by omega) (fun _ ↦ by simp [GraphRAM.step])
  have b₃ := ruralDivisions_aux_boundedWrite (j := 1) (v := 4) b₂ (by omega)
  have z := ruralDivisions_aux_runs.write (op := .add 3 27 1) (j := 3) (v := a+4)
    b₃ (by omega) (fun _ ↦ by simp [GraphRAM.step,source])
  refine ⟨_,s.seq (x.seq (y.seq z)),ruralDivisions_aux_boundedWrite b₃ (by omega),
    by simp,by simp,by simp [one],by simp,?_,?_⟩
  · intro j
    repeat' rw [Function.update_of_ne (by omega)]
    exact src j
  intro _ _ _
  omega

private theorem ruralDivisions_aux_copying.step (h : ruralDivisions_aux_copying B a l k m)
    (sep : l.length < a) (room : a+l.length ≤ B) (more : 4+k < l.length) :
    ∃ v, ruralDivisions_aux_runs ruralDivisions_aux_copyLeft B m 4 v ∧
      ruralDivisions_aux_copying B a l (k+1) v := by
  let j : Fin l.length := ⟨4+k,more⟩
  have idx : j.val = 4+k := rfl
  have word : m (a+(4+k)) = l.get j := h.input j
  have le := h.bound (a+(4+k))
  rw [word] at le
  have load := ruralDivisions_aux_runs.write (op := .load 4 3) (j := 4) h.bound le
    (fun _ ↦ by simp [GraphRAM.step,h.src,word])
  have b₁ := ruralDivisions_aux_boundedWrite (j := 4) h.bound le
  have inc₁ := ruralDivisions_aux_runs.write (op := .add 3 3 2) (j := 3) (v := a+(4+k)+1)
    b₁ (by omega) (fun _ ↦ by simp [GraphRAM.step,h.src,h.unit])
  have b₂ := ruralDivisions_aux_boundedWrite (j := 3) (v := a+(4+k)+1) b₁ (by omega)
  have inc₂ := ruralDivisions_aux_runs.write (op := .add 1 1 2) (j := 1) (v := 4+k+1)
    b₂ (by omega) (fun _ ↦ by simp [GraphRAM.step,h.dst,h.unit])
  have b₃ := ruralDivisions_aux_boundedWrite (j := 1) (v := 4+k+1) b₂ (by omega)
  have save := ruralDivisions_aux_runs.write (op := .store 1 4) (j := 4+k+1)
    b₃ le (fun _ ↦ by simp [GraphRAM.step])
  refine ⟨_,load.seq (inc₁.seq (inc₂.seq save)),ruralDivisions_aux_boundedWrite b₃ le,
    ?_,?_,?_,?_,?_,?_⟩
  · simp [h.len]
  · rw [Function.update_of_ne (by omega)]
    simp [Nat.add_assoc]
  · simp [show 2 ≠ 4+k+1 by omega,h.unit]
  · rw [Function.update_of_ne (by omega)]
    simp [Nat.add_assoc]
  · intro t
    simp [show a+t.val ≠ 4+k+1 by omega,show a+t.val ≠ 1 by omega,
      show a+t.val ≠ 3 by omega,show a+t.val ≠ 4 by omega,h.input]
  intro t ht lt
  by_cases eq : t = j
  · subst t
    rw [idx,Function.update_self]
  have ne : t.val ≠ 4+k := fun e ↦ eq (Fin.ext e)
  have old := h.tail t ht (by omega)
  repeat' rw [Function.update_of_ne (by omega)]
  exact old

end

section

variable {B a : ℕ} {l : List ℕ} {m : ℕ → ℕ}

private theorem ruralDivisions_aux_copying.head
    (h : ruralDivisions_aux_copying B a l (l.length-4) m)
    (sep : l.length < a) (room : a+l.length ≤ B) (long : 5 ≤ l.length) :
    ∃ n, ruralDivisions_aux_runs ruralDivisions_aux_pointHead B m 5 n ∧
      (∀ j, n j ≤ B) ∧ n 1 = a ∧ n 2 = a+1 ∧ n 3 = a+2 ∧ n 4 = a+3 ∧
      ∀ j, j = 0 ∨ 5 ≤ j → n j = m j := by
  have endPos : m 3 = a+l.length := by rw [h.src]; omega
  have base := ruralDivisions_aux_runs.write (op := .sub 1 3 0) (j := 1) (v := a)
    h.bound (by omega) (fun _ ↦ by simp [GraphRAM.step,endPos,h.len])
  have b₁ := ruralDivisions_aux_boundedWrite (j := 1) (v := a) h.bound (by omega)
  have plus := ruralDivisions_aux_runs.write (op := .add 3 1 2) (j := 3) (v := a+1)
    b₁ (by omega) (fun _ ↦ by simp [GraphRAM.step,h.unit])
  have b₂ := ruralDivisions_aux_boundedWrite (j := 3) (v := a+1) b₁ (by omega)
  have next := ruralDivisions_aux_runs.write (op := .add 3 3 2) (j := 3) (v := a+2)
    b₂ (by omega) (fun _ ↦ by simp [GraphRAM.step,h.unit,Nat.add_assoc])
  have b₃ := ruralDivisions_aux_boundedWrite (j := 3) (v := a+2) b₂ (by omega)
  have last := ruralDivisions_aux_runs.write (op := .add 4 3 2) (j := 4) (v := a+3)
    b₃ (by omega) (fun _ ↦ by simp [GraphRAM.step,h.unit,Nat.add_assoc])
  have b₄ := ruralDivisions_aux_boundedWrite (j := 4) (v := a+3) b₃ (by omega)
  have second := ruralDivisions_aux_runs.write (op := .add 2 1 2) (j := 2) (v := a+1)
    b₄ (by omega) (fun _ ↦ by simp [GraphRAM.step,h.unit])
  refine ⟨_,base.seq (plus.seq (next.seq (last.seq second))),
    ruralDivisions_aux_boundedWrite b₄ (by omega),by simp,by simp,by simp,by simp,?_⟩
  intro j hj
  simp [show j ≠ 1 by omega,show j ≠ 2 by omega,show j ≠ 3 by omega,show j ≠ 4 by omega]

private theorem ruralDivisions_aux_copying.finish
    (h : ruralDivisions_aux_copying B a l (l.length-4) m)
    (sep : l.length < a) (room : a+l.length ≤ B) (long : 5 ≤ l.length) :
    ∃ n, ruralDivisions_aux_runs (ruralDivisions_aux_pointHead.seq ruralDivisions_aux_loadHead)
        B m 9 n ∧ n 0 = l.length ∧ ∀ j : Fin l.length, n (j.val+1) = l.get j := by
  obtain ⟨v,point,b,one,two,three,four,keep⟩ := h.head sep room long
  have get (j : Fin l.length) : v (a+j.val) = l.get j :=
    (keep _ (.inr (by omega))).trans (h.input j)
  have first := ruralDivisions_aux_runs.write (op := .load 1 1) (j := 1) b (b a)
    (fun _ ↦ by simp [GraphRAM.step,one])
  have b₁ := ruralDivisions_aux_boundedWrite (j := 1) b (b a)
  have second := ruralDivisions_aux_runs.write (op := .load 2 2) (j := 2) b₁ (b (a+1))
    (fun _ ↦ by simp (disch := omega) only [GraphRAM.step,Function.update_of_ne,two])
  have b₂ := ruralDivisions_aux_boundedWrite (j := 2) b₁ (b (a+1))
  have third := ruralDivisions_aux_runs.write (op := .load 3 3) (j := 3) b₂ (b (a+2))
    (fun _ ↦ by simp (disch := omega) only [GraphRAM.step,Function.update_of_ne,three])
  have b₃ := ruralDivisions_aux_boundedWrite (j := 3) b₂ (b (a+2))
  have fourth := ruralDivisions_aux_runs.write (op := .load 4 4) (j := 4) b₃ (b (a+3))
    (fun _ ↦ by simp (disch := omega) only [GraphRAM.step,Function.update_of_ne,four])
  refine ⟨_,point.seq (first.seq (second.seq (third.seq fourth))),?_,?_⟩
  · simpa using (keep 0 (.inl rfl)).trans h.len
  intro j
  by_cases small : j.val < 4
  · rw [← get j]
    interval_cases hval : j.val <;> simp [hval]
  have old := (keep (j.val+1) (.inr (by omega))).trans (h.tail j (by omega) (by omega))
  repeat' rw [Function.update_of_ne (by omega)]
  exact old

/-- Copy a completed path pair or division to the required output
positions, charging each load, store, cursor increment and comparison. -/
theorem ruralDivisions_aux_shipRun (bound : ∀ j, m j ≤ B) (one : m 2 = 1)
    (source : m 27 = a) (endPos : m 28 = a+l.length) (sep : l.length < a) (long : 5 ≤ l.length)
    (src : ∀ j : Fin l.length, m (a+j.val) = l.get j) :
    ∃ n, ruralDivisions_aux_runs ruralDivisions_aux_ship B m (5*l.length+13) n ∧
      n 0 = l.length ∧ ∀ j : Fin l.length, n (j.val+1) = l.get j := by
  have room := bound 28
  rw [endPos] at room
  obtain ⟨v,start,init⟩ := ruralDivisions_aux_copyInitial bound one source endPos sep long src
  obtain ⟨w,run,done⟩ := ruralDivisions_aux_runs.loop
    (a := ruralDivisions_aux_copyLeft) (d := 4) (x := 1) (y := 0)
    (I := ruralDivisions_aux_copying B a l) (l.length-5) init
    (fun _ hk _ state ↦ state.step sep room (by omega))
    (fun _ _ _ state ↦ state.bound)
    (fun _ _ _ state ↦ by rw [state.dst,state.len]; omega)
    (fun _ state ↦ by rw [state.dst,state.len]; omega)
  rw [show l.length-5+1 = l.length-4 by omega] at done run
  obtain ⟨n,finish,output⟩ := done.finish sep room long
  exact ⟨n,((start.seq run).seq finish).mono (by omega),output⟩

end

theorem ruralDivisions_aux_runs.finalBound {f : ruralDivisions_aux_fragment}
    {B t : ℕ} {m n : ℕ → ℕ} (run : ruralDivisions_aux_runs f B m t n)
    (bound : ∀ j, m j ≤ B) : ∀ j, n j ≤ B := by
  obtain ⟨k,_,trace⟩ := run (f.place 0) 0 (by intro j op h; rwa [Nat.zero_add])
  obtain ⟨pc,v,_,_,_,safe,_,last⟩ := trace.states bound
  rw [← last]
  exact safe k le_rfl

namespace ruralDivisions_aux_instance

open Function (update)
open ruralDivisions_aux_fragment (atom seq)

/-- Read the discriminant of the search answer. A cross starts with the
pair tag 3. The only other possible result is the single false bit. -/
private def readCross := seq (atom (.one 0)) ((atom (.one 1)).unlessLT 1 0)

private theorem pathResult.test {i : ruralDivisions_aux_instance} {m : ℕ → ℕ} {B : ℕ}
    (h : i.pathResult true m) (bound : ∀ j, m j ≤ B) (space : 1 ≤ B) :
    ∃ n, ruralDivisions_aux_runs readCross B m 3 n ∧ i.pathResult false n := by
  obtain ⟨out,dst,ok,layout,_,words⟩ := h
  let v := update m 0 1
  have init := ruralDivisions_aux_runs.write (op := .one 0) (j := 0) bound space (fun _ ↦ rfl)
  have safe : ∀ j, v j ≤ B := ruralDivisions_aux_boundedWrite bound space
  have back (flag : Bool) (n : ℕ → ℕ) (len : n 0 = 1) (value : n 1 = flag.toNat)
      (eq : flag = decide (ruralDivisions_aux_cross i.graph i.corners)) : i.pathResult false n := by
    refine ⟨_,_,?_,.bit flag,len,?_⟩
    · simp [crossAnswer,eq]
    intro j
    have zero : j.val = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ j.isLt)
    have same : j = ⟨0,by simp⟩ := Fin.ext zero
    rw [same]
    exact value
  unfold crossAnswer at ok
  by_cases cross : ruralDivisions_aux_cross i.graph i.corners
  · rw [if_pos ⟨rfl,cross⟩] at ok
    obtain ⟨P,Q,_,_,_,rfl⟩ := ok
    cases layout
    have tag : m 1 = 3 := words ⟨0,by simp⟩
    have write := ruralDivisions_aux_runs.write (op := .one 1) (j := 1) safe space (fun _ ↦ rfl)
    have enter := ruralDivisions_aux_runs.enter (x := 1) (y := 0) safe
      (by simp [v,tag]) write
    exact ⟨_,init.seq enter,back true _ (by simp [v]) (Function.update_self ..) (by simp [cross])⟩
  simp only [cross,decide_false,and_false,ite_false] at ok
  subst out
  cases layout
  have tag : m 1 = 0 := words ⟨0,by simp⟩
  have skip := ruralDivisions_aux_runs.skip (x := 1) (y := 0) (a := atom (.one 1)) safe
    (by simp [v,tag])
  exact ⟨v,(init.seq skip).mono (by decide),back false _ (Function.update_self ..)
    (by simp [v,tag]) (by simp [cross])⟩

end ruralDivisions_aux_instance

theorem ruralDivisions_aux_scannedPaths.decision (search : ruralDivisions_aux_scannedPaths true) :
    ruralDivisions_aux_scannedPaths false := by
  obtain ⟨f,a,b,run⟩ := search
  refine ⟨f.seq ruralDivisions_aux_instance.readCross,a+3,b,?_⟩
  intro i B space m bound h
  have pos : 1 ≤ (i.u+i.m+2)^b := by exact Nat.one_le_pow _ _ (by omega)
  obtain ⟨n,steps,out⟩ := run i B space m bound h
  obtain ⟨v,finish,ok⟩ := out.test (steps.finalBound bound) (pos.trans space)
  refine ⟨v,(steps.seq finish).mono ?_,ok⟩
  rw [Nat.add_mul,Nat.add_mul]
  exact Nat.add_le_add_left (by nlinarith) _

end

section

open Complex Metric

/- Thomassen, Proposition 2.11. Record the absence of a surrounding cycle
in a chain of short subarcs by continuing a logarithm along the chain.
On a surrounding circle the argument instead gains one complete turn. -/

private theorem jordanCurves_aux_turn (p : ℂ) {r : ℝ} (hr : 0 < r)
    (F : ℂ → ℂ) (cont : Continuous F) (nz : ∀ z, F z ≠ 0)
    (bound : ∀ z ∈ sphere p r, F z = z - p) : False := by
  let f : C(ℂ, ℂ) := ⟨F,cont⟩
  obtain ⟨g,⟨_,eq⟩,_⟩ := Complex.isCoveringMapOn_exp.existsUnique_continuousMap_lifts
    f (a₀ := p) (Complex.exp_log (nz p)) (fun z ↦ nz z)
  let c (t : ℝ) := p + r * exp (t * I)
  have mem (t) : c t ∈ sphere p r := by
    rw [mem_sphere,dist_eq_norm]
    simp [c,norm_exp,abs_of_pos hr]
  let l (t : ℝ) := g (c t) - t * I
  have he (t) : exp (l t) = r := by
    have e : exp (g (c t)) = F (c t) := congrFun eq (c t)
    unfold l
    rw [exp_sub,e,bound _ (mem t)]
    simp [c,exp_ne_zero]
  have same := Complex.isCoveringMap_exp.const_of_comp
    (show Continuous l by unfold l c; fun_prop)
    (fun a b ↦ Subtype.ext ((he a).trans (he b).symm)) (2 * Real.pi) 0
  have close : c (2 * Real.pi) = c 0 := by simp [c,exp_two_pi_mul_I]
  have h : ((2 * Real.pi : ℝ) : ℂ) * I = 0 := by
    unfold l at same
    rw [close,ofReal_zero,zero_mul,sub_zero] at same
    exact sub_eq_self.mp same
  exact (mul_ne_zero (ofReal_ne_zero.mpr (by positivity)) I_ne_zero) h

/-- Continue the logarithm of z − p along an arc and extend its two
coordinates continuously across the plane. Only values on the arc are
prescribed. -/
private theorem jordanCurves_aux_arcLog {K : Set ℂ} (arc : unitInterval ≃ₜ K)
    {p : ℂ} (out : p ∉ K) :
    ∃ g : ℂ → ℂ, Continuous g ∧ ∀ z ∈ K, exp (g z) = z - p := by
  have nz (t : unitInterval) : (arc t).val - p ≠ 0 :=
    sub_ne_zero.mpr fun e ↦ out (e ▸ (arc t).property)
  let f : C(unitInterval, {z : ℂ // z ≠ 0}) :=
    ⟨fun t ↦ ⟨(arc t).val - p,nz t⟩,by fun_prop⟩
  obtain ⟨l,eq,_⟩ := Complex.isCoveringMap_exp.exists_path_lifts f
    (log ((arc 0).val - p)) (Subtype.ext (exp_log (nz 0)).symm)
  let k : C(K, ℂ) := l.comp ⟨arc.symm,arc.symm.continuous⟩
  have compact : IsCompact K :=
    isCompact_iff_compactSpace.mpr (arc.compactSpace)
  obtain ⟨x,hx⟩ := (show C(K, ℝ) from ⟨fun z ↦ (k z).re,by fun_prop⟩).exists_extension'
    compact.isClosed.isClosedEmbedding_subtypeVal
  obtain ⟨y,hy⟩ := (show C(K, ℝ) from ⟨fun z ↦ (k z).im,by fun_prop⟩).exists_extension'
    compact.isClosed.isClosedEmbedding_subtypeVal
  refine ⟨fun z ↦ x z + y z * I,by fun_prop,?_⟩
  intro z hz
  let a : K := ⟨z,hz⟩
  change exp ((x z : ℂ) + y z * I) = z - p
  rw [show x z = (k a).re from congrFun hx a,show y z = (k a).im from congrFun hy a,
    re_add_im]
  have h : exp (l (arc.symm a)) = (arc (arc.symm a)).val - p :=
    congrArg Subtype.val (congrFun eq (arc.symm a))
  rw [arc.apply_symm_apply] at h
  exact h

private theorem jordanCurves_aux_surround {K U V : Set ℂ} (closed : IsClosed K)
    (hu : IsOpen U) (hv : IsOpen V) (cover : Kᶜ ⊆ U ∪ V)
    (off : ∀ z ∈ Kᶜ, z ∈ U → z ∈ V → False)
    {p : ℂ} (hp : p ∈ Kᶜ ∩ U) {r : ℝ} (hr : 0 < r)
    (outside : sphere p r ⊆ Kᶜ) (hit : (sphere p r ∩ V).Nonempty)
    (branch : ∃ g : ℂ → ℂ, Continuous g ∧ ∀ z ∈ K, exp (g z) = z - p) : False := by
  obtain ⟨g,cg,eq⟩ := branch
  let W := Kᶜ ∩ U
  have op : IsOpen W := closed.isOpen_compl.inter hu
  have bd : frontier W ⊆ K := by
    intro z hz
    by_contra out
    rcases cover out with a|b
    · exact hz.2 (op.interior_eq.symm ▸ (show z ∈ W from ⟨out,a⟩))
    obtain ⟨w,wv,wk,wu⟩ := mem_closure_iff.mp hz.1 V hv b
    exact off _ wk wu wv
  let F := W.piecewise (fun z ↦ exp (g z)) (fun z ↦ z - p)
  have cont : Continuous F := Continuous.piecewise (fun z hz ↦ eq _ (bd hz))
    cg.cexp (continuous_id.sub continuous_const)
  apply jordanCurves_aux_turn p hr F cont
  · intro z
    by_cases h : z ∈ W
    · rw [show F z = exp (g z) from Set.piecewise_eq_of_mem _ _ _ h]
      exact exp_ne_zero _
    rw [show F z = z - p from Set.piecewise_eq_of_notMem _ _ _ h]
    exact sub_ne_zero.mpr fun e ↦ h (e.symm ▸ hp)
  intro z hz
  have pre := isPreconnected_sphere
    (show 1 < Module.rank ℝ ℂ by rw [Complex.rank_real_complex]; exact Nat.one_lt_ofNat) p r
  have miss : z ∉ W := by
    intro h
    obtain ⟨y,hy,yu,yv⟩ := pre U V hu hv (outside.trans cover) ⟨z,hz,h.2⟩ hit
    exact off _ (outside hy) yu yv
  exact Set.piecewise_eq_of_notMem _ _ _ miss

/-- Thomassen, Proposition 2.11. A separating arc would strand a point
away from a large circle. Continuation along the arc permits filling the
inside without a zero, contradicting the turn on the circle. -/
private theorem jordanCurves_aux_arcComplement {K : Set ℂ} (arc : unitInterval ≃ₜ K) :
    IsPreconnected Kᶜ := by
  have compact : IsCompact K := isCompact_iff_compactSpace.mpr arc.compactSpace
  intro U V hu hv cover hx hy
  obtain ⟨x,hx⟩ := hx
  obtain ⟨y,hy⟩ := hy
  obtain ⟨r,sub⟩ := (Metric.isBounded_iff_subset_ball (0 : ℂ)).mp
    ((compact.insert x).insert y).isBounded
  obtain ⟨z,hz⟩ := NormedField.exists_lt_norm ℂ (3*r)
  have large (u) (h : u ∈ insert y (insert x K)) : ‖u‖ < r := by
    simpa using sub h
  have far (a) (ha : a ∈ insert y (insert x K)) :
      0 < Dist.dist z a ∧ sphere a (Dist.dist z a) ⊆ Kᶜ := by
    have tri := norm_sub_norm_le z a
    rw [← dist_eq_norm] at tri
    constructor
    · linarith [large a ha,norm_nonneg a]
    intro t ht h
    have near := dist_triangle t 0 a
    rw [dist_zero_right,dist_zero_left,mem_sphere.mp ht] at near
    linarith [large a ha,large t (.inr (.inr h))]
  have out : z ∉ K := fun h ↦ by linarith [large z (.inr (.inr h)),norm_nonneg z]
  by_contra no
  have off (w) (hw : w ∈ Kᶜ) (a : w ∈ U) (b : w ∈ V) : False := no ⟨w,hw,a,b⟩
  rcases cover out with u|v
  · obtain ⟨hr,hs⟩ := far y (.inl rfl)
    exact jordanCurves_aux_surround compact.isClosed hv hu
      (by rwa [Set.union_comm]) (fun w h b a ↦ off w h a b) hy hr hs
      ⟨z,mem_sphere.mpr rfl,u⟩ (jordanCurves_aux_arcLog arc hy.1)
  obtain ⟨hr,hs⟩ := far x (.inr (.inl rfl))
  exact jordanCurves_aux_surround compact.isClosed hu hv cover off hx hr hs
    ⟨z,mem_sphere.mpr rfl,v⟩ (jordanCurves_aux_arcLog arc hx.1)

/-- The countable set A used at the start of Thomassen, Theorem 3.1.
The last segment can be chosen in a ball tangent to the boundary. -/
theorem jordanCurves_aux_accessible {U : Set ℂ} (op : IsOpen U) :
    ∃ A : Set ℂ, A.Countable ∧ A ⊆ frontier U ∧ frontier U ⊆ closure A ∧
      ∀ x ∈ A, ∃ y ∈ U, openSegment ℝ y x ⊆ U := by
  let S := {x ∈ frontier U | ∃ y ∈ U, openSegment ℝ y x ⊆ U}
  obtain ⟨A,count,sub,dense⟩ := TopologicalSpace.exists_countable_dense_subset S
  refine ⟨A,count,fun _ h ↦ (sub h).1,?_,fun _ h ↦ (sub h).2⟩
  refine Set.Subset.trans ?_ (closure_minimal dense isClosed_closure)
  intro x hx
  have out (z) (hz : z ∈ frontier U) : z ∉ U := by
    rw [op.frontier_eq] at hz
    exact hz.2
  have proper : U ≠ Set.univ := fun h ↦ out _ hx (h.symm ▸ Set.mem_univ _)
  rw [Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨y,hy,near⟩ := Metric.mem_closure_iff.mp hx.1 (ε/2) (half_pos hε)
  obtain ⟨z,bz,eq⟩ := exists_mem_frontier_infDist_compl_eq_dist hy proper
  have ne : y ≠ z := fun e ↦ out z bz (e ▸ hy)
  have pos : 0 < infDist y Uᶜ := eq.symm ▸ dist_pos.mpr ne
  have seg : openSegment ℝ y z ⊆ U := by
    apply Set.Subset.trans _ (ball_infDist_compl_subset (x := y))
    exact openSegment_subset_ball_of_ne (mem_closedBall_self pos.le)
      (mem_closedBall.mpr (by rw [dist_comm,eq])) ne
  refine ⟨z,⟨bz,y,hy,seg⟩,?_⟩
  have le : infDist y Uᶜ ≤ Dist.dist y x := infDist_le_dist_of_mem (out _ hx)
  rw [dist_comm y x,eq] at le
  linarith [dist_triangle x y z]

/-- Any closed proper subset of a Jordan curve fits in an arc of the
curve. Start the angular parametrization at an omitted point and discard
a short initial interval. -/
private theorem jordanCurves_aux_trimArc {K S : Set ℂ}
    (f : ↥K ≃ₜ ↥(sphere (0 : ℂ) 1)) (closed : IsClosed S) (sub : S ⊆ K)
    {x : ℂ} (hx : x ∈ K) (out : x ∉ S) :
    ∃ A : Set ℂ, S ⊆ A ∧ A ⊆ K ∧ Nonempty (unitInterval ≃ₜ A) := by
  let h : ↥K ≃ₜ Circle := f
  obtain ⟨a,ha⟩ := Circle.exp_surjective (h ⟨x,hx⟩)
  let g (t : ℝ) := (h.symm (Circle.exp t)).val
  have cg : Continuous g := continuous_subtype_val.comp
    (h.symm.continuous.comp Circle.exp.continuous)
  have ga : g a = x := by simp [g,ha]
  obtain ⟨ε,pos,ball⟩ := Metric.isOpen_iff.mp (closed.isOpen_compl.preimage cg)
    a (show g a ∉ S by rwa [ga])
  obtain ⟨b,ab,lt⟩ := exists_between (show a < min (a+ε) (a+2*Real.pi) by
    exact lt_min (by linarith) (by linarith [Real.pi_pos]))
  have endpt := (lt_min_iff.mp lt).2
  let D := Set.Icc b (a + 2*Real.pi)
  let k : ↥D → ℂ := fun t ↦ g t
  have inj : Injective k := by
    intro i j eq
    apply Subtype.ext
    exact Circle.exp_injOn_Icc (by linarith : a + 2*Real.pi - b < 2*Real.pi)
      i.property j.property (h.symm.injective (Subtype.ext eq))
  let e := Equiv.ofInjective k inj
  have ce : Continuous e := (cg.comp continuous_subtype_val).subtype_mk _
  refine ⟨Set.range k,?_,?_,⟨(iccHomeoI _ _ endpt).symm.trans
    ce.homeoOfEquivCompactToT2⟩⟩
  · intro y hy
    have mem : h ⟨y,sub hy⟩ ∈ Circle.exp '' Set.Icc a (a+2*Real.pi) := by
      rw [Circle.periodic_exp.image_Icc (by positivity),Circle.exp_surjective.range_eq]
      trivial
    obtain ⟨t,ht,eq⟩ := mem
    have gt : g t = y := by simp [g,eq]
    have bt : b ≤ t := by
      by_contra! l
      have small : t ∈ Metric.ball a ε := by
        rw [Metric.mem_ball,Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr ht.1)]
        linarith [(lt_min_iff.mp lt).1]
      exact (show g t ∉ S from ball small) (gt.symm ▸ hy)
    exact ⟨⟨t,bt,ht.2⟩,gt⟩
  rintro _ ⟨t,rfl⟩
  exact (h.symm (Circle.exp t)).property

/-- Boundary assertion of Thomassen, Theorem 2.12. Once there are two
different regions, a proper subarc cannot contain the frontier of one:
its complement is connected by Proposition 2.11. -/
private theorem jordanCurves_aux_fullBoundary {K : Set ℂ}
    (f : ↥K ≃ₜ ↥(sphere (0 : ℂ) 1)) {x y : ℂ} (hx : x ∈ Kᶜ) (hy : y ∈ Kᶜ)
    (diff : y ∉ connectedComponentIn Kᶜ x) :
    frontier (connectedComponentIn Kᶜ x) = K := by
  have closed : IsClosed K := (isCompact_iff_compactSpace.mpr f.symm.compactSpace).isClosed
  let U := connectedComponentIn Kᶜ x
  have op : IsOpen U := closed.isOpen_compl.connectedComponentIn
  have sub : frontier U ⊆ K := by
    intro z hz
    by_contra out
    have oz : IsOpen (connectedComponentIn Kᶜ z) := closed.isOpen_compl.connectedComponentIn
    obtain ⟨w,hw,h⟩ := mem_closure_iff.mp hz.1 _ oz (mem_connectedComponentIn out)
    have eq : U = connectedComponentIn Kᶜ z :=
      (connectedComponentIn_eq h).trans (connectedComponentIn_eq hw).symm
    apply hz.2
    rw [op.interior_eq,eq]
    exact mem_connectedComponentIn out
  refine Set.Subset.antisymm sub ?_
  intro z hz
  by_contra miss
  obtain ⟨A,bd,ak,⟨arc⟩⟩ := jordanCurves_aux_trimArc f isClosed_frontier sub hz miss
  have cover : Aᶜ ⊆ U ∪ (closure U)ᶜ := by
    intro t ht
    by_cases h : t ∈ U
    · exact .inl h
    exact .inr (fun c ↦ ht (bd ⟨c,fun m ↦ h (interior_subset m)⟩))
  have out : y ∉ closure U := by
    intro h
    exact hy (sub ⟨h,fun m ↦ diff (interior_subset m)⟩)
  obtain ⟨w,_,inside,away⟩ := jordanCurves_aux_arcComplement arc U (closure U)ᶜ
    op isClosed_closure.isOpen_compl cover ⟨x,fun a ↦ hx (ak a),mem_connectedComponentIn hx⟩
    ⟨y,fun a ↦ hy (ak a),out⟩
  exact away (subset_closure inside)

/- Thomassen, Lemmas 2.3–2.5. Use parity of a turn to test crossings.
For an arc P and a point x off the arc, continue a square root of P(t)-x
from one end to the other. Its final-to-initial ratio is independent of the
initial choice. The two ways round the parameter square of two disjoint
arcs must give the same ratio. -/

def jordanCurves_aux_transport (P : C(unitInterval, ℂ)) (x : ℂ) :=
  if h : ∃ l : C(unitInterval, ℂ), ∀ t, exp (l t) = P t - x then
    exp ((h.choose 1 - h.choose 0) / 2) else 1

private theorem jordanCurves_aux_nonzero (P : C(unitInterval, ℂ)) (x : ℂ) :
    jordanCurves_aux_transport P x ≠ 0 := by
  unfold jordanCurves_aux_transport
  split
  · exact exp_ne_zero _
  exact one_ne_zero

private theorem jordanCurves_aux_liftPath (P : C(unitInterval, ℂ)) {x : ℂ}
    (off : ∀ t, P t ≠ x) : ∃ l : C(unitInterval, ℂ), ∀ t, exp (l t) = P t - x := by
  let f : C(unitInterval, {z : ℂ // z ≠ 0}) :=
    ⟨fun t ↦ ⟨P t - x,sub_ne_zero.mpr (off t)⟩,by fun_prop⟩
  obtain ⟨l,eq,_⟩ := Complex.isCoveringMap_exp.exists_path_lifts f
    (log (P 0 - x)) (Subtype.ext (exp_log (sub_ne_zero.mpr (off 0))).symm)
  exact ⟨l,fun t ↦ congrArg Subtype.val (congrFun eq t)⟩

private theorem jordanCurves_aux_square (P : C(unitInterval, ℂ)) {x : ℂ}
    (off : ∀ t, P t ≠ x) :
    jordanCurves_aux_transport P x ^ 2 = (P 1 - x) / (P 0 - x) := by
  have h := jordanCurves_aux_liftPath P off
  unfold jordanCurves_aux_transport
  rw [dite_eq_left h,pow_two,← exp_add,add_halves,exp_sub,h.choose_spec,h.choose_spec]

private theorem jordanCurves_aux_ratio (P : C(unitInterval, ℂ)) {x a : ℂ}
    (off : ∀ t, P t ≠ x) (l : unitInterval → ℂ) (cont : Continuous l)
    (val : ∀ t, exp (l t) = a * (P t - x)) :
    jordanCurves_aux_transport P x = exp ((l 1 - l 0) / 2) := by
  have h := jordanCurves_aux_liftPath P off
  let d (t) := l t - h.choose t
  have e (t) : exp (d t) = a := by
    unfold d
    rw [exp_sub,val,h.choose_spec,mul_div_cancel_right₀ _ (sub_ne_zero.mpr (off t))]
  have same := Complex.isCoveringMap_exp.const_of_comp
    (show Continuous d from cont.sub h.choose.continuous)
    (fun s t ↦ Subtype.ext ((e s).trans (e t).symm)) 1 0
  have eq : h.choose 1 - h.choose 0 = l 1 - l 0 := by
    unfold d at same
    linear_combination -same
  unfold jordanCurves_aux_transport
  rw [dite_eq_left h,eq]

private theorem jordanCurves_aux_rectangle (P Q : C(unitInterval, ℂ))
    (off : ∀ s t, P s ≠ Q t) :
    jordanCurves_aux_transport P (Q 1) * jordanCurves_aux_transport Q (P 0) =
    jordanCurves_aux_transport P (Q 0) * jordanCurves_aux_transport Q (P 1) := by
  let _ : ContractibleSpace unitInterval :=
    (convex_Icc (0 : ℝ) 1).contractibleSpace ⟨0,Set.left_mem_Icc.mpr zero_le_one⟩
  let _ : LocallyPathConnectedSpace unitInterval :=
    (convex_Icc (0 : ℝ) 1).locallyPathConnectedSpace
  let f : C(unitInterval × unitInterval, ℂ) := ⟨fun z ↦ P z.1 - Q z.2,by fun_prop⟩
  obtain ⟨l,⟨_,eq⟩,_⟩ := Complex.isCoveringMapOn_exp.existsUnique_continuousMap_lifts f
    (a₀ := (0,0)) (exp_log (sub_ne_zero.mpr (off 0 0))) (fun z ↦ sub_ne_zero.mpr (off _ _))
  have e (s t) : exp (l (s,t)) = P s - Q t := congrFun eq (s,t)
  have a (t) := jordanCurves_aux_ratio P (x := Q t) (a := 1) (fun s ↦ off s t)
    (fun s ↦ l (s,t)) (by fun_prop) (fun s ↦ by rw [e,one_mul])
  have b (s) := jordanCurves_aux_ratio Q (x := P s) (a := -1) (fun t ↦ (off s t).symm)
    (fun t ↦ l (s,t)) (by fun_prop) (fun t ↦ by rw [e,neg_one_mul,neg_sub])
  rw [a,a,b,b,← exp_add,← exp_add]
  congr 1
  ring

private def jordanCurves_aux_row (T : Fin 3 → ℂ → ℂ) (b : Fin 3 → ℂ) :=
  T 0 (b 1) * T 0 (b 2) * T 1 (b 0) * T 1 (b 2) * T 2 (b 0) * T 2 (b 1)

private def jordanCurves_aux_product (b : Fin 3 → ℂ) (x : ℂ) :=
  (b 0 - x) * (b 1 - x) * (b 2 - x)

/-- Multiplying the six rectangle identities for two rows of K₃,₃
leaves a change of sign: the common denominator has odd exponent. -/
private theorem jordanCurves_aux_pairParity (T S : Fin 3 → ℂ → ℂ) (b : Fin 3 → ℂ)
    {x y : ℂ} (ne : x ≠ y)
    (left : ∀ j, T j y ^ 2 = (b j - y) / (x - y))
    (right : ∀ j, S j x ^ 2 = (b j - x) / (y - x))
    (rect : ∀ j k, j ≠ k → T j (b k) * S k x = T j y * S k (b j)) :
    jordanCurves_aux_row T b * jordanCurves_aux_product b x =
      -(jordanCurves_aux_row S b * jordanCurves_aux_product b y) := by
  have h : jordanCurves_aux_row T b * (S 0 x ^ 2 * S 1 x ^ 2 * S 2 x ^ 2) =
      jordanCurves_aux_row S b * (T 0 y ^ 2 * T 1 y ^ 2 * T 2 y ^ 2) := by
    let lhs (j k) := T j (b k) * S k x
    let rhs (j k) := T j y * S k (b j)
    have pair (j k) (d : j ≠ k) : lhs j k = rhs j k := rect j k d
    calc
      _ = lhs 0 1 * lhs 0 2 * lhs 1 0 * lhs 1 2 * lhs 2 0 * lhs 2 1 := by
        simp only [lhs,jordanCurves_aux_row,pow_two]
        ac_rfl
      _ = rhs 0 1 * rhs 0 2 * rhs 1 0 * rhs 1 2 * rhs 2 0 * rhs 2 1 := by
        simp only [pair 0 1 (by decide),pair 0 2 (by decide),pair 1 0 (by decide),
          pair 1 2 (by decide),pair 2 0 (by decide),pair 2 1 (by decide)]
      _ = _ := by
        simp only [rhs,jordanCurves_aux_row,pow_two]
        ac_rfl
  simp only [left,right,div_mul_div_comm] at h
  rw [← mul_div_assoc,← mul_div_assoc] at h
  rw [show y - x = -(x - y) by ring] at h
  rw [neg_mul_neg,mul_neg,div_neg] at h
  have d : (x - y) * (x - y) * (x - y) ≠ 0 := by
    have := sub_ne_zero.mpr ne
    exact mul_ne_zero (mul_ne_zero this this) this
  unfold jordanCurves_aux_product
  exact neg_eq_iff_eq_neg.mp ((div_left_inj₀ d).mp (by rw [neg_div]; exact h))

/-- Thomassen, Lemma 2.5. Opposite edges of K₃,₃ cannot all be
disjoint. The argument allows edges with a common end to overlap. -/
private theorem jordanCurves_aux_K33 (a b : Fin 3 → ℂ)
    (P : Fin 3 → Fin 3 → C(unitInterval, ℂ))
    (start : ∀ i j, P i j 0 = a i) (finish : ∀ i j, P i j 1 = b j)
    (off : ∀ i k, i ≠ k → ∀ j l, j ≠ l → ∀ s t, P i j s ≠ P k l t) : False := by
  let T i j := jordanCurves_aux_transport (P i j)
  have avoids (i k) (d : i ≠ k) (j t) : P i j t ≠ a k := by
    obtain ⟨l,ne⟩ := exists_ne j
    rw [← start k l]
    exact off i k d j l ne.symm t 0
  have sq (i k) (d : i ≠ k) (j) : T i j (a k) ^ 2 = (b j - a k) / (a i - a k) := by
    simpa only [start,finish] using jordanCurves_aux_square (P i j) (avoids i k d j)
  let R i := jordanCurves_aux_row (T i) b * jordanCurves_aux_product b (a i)
  have pair (i k) (d : i ≠ k) : R i = -R k := by
    have ne : a i ≠ a k := by rw [← start i 0]; exact avoids i k d 0 0
    apply jordanCurves_aux_pairParity (T i) (T k) b ne (sq i k d) (sq k i d.symm)
    intro j l h
    simpa only [start,finish] using jordanCurves_aux_rectangle (P i j) (P k l) (off i k d j l h)
  have val : R 0 = 0 := by
    have h : R 0 = -R 0 := by
      calc
        R 0 = -R 1 := pair 0 1 (by decide)
        _ = R 2 := by rw [pair 1 2 (by decide),neg_neg]
        _ = -R 0 := pair 2 0 (by decide)
    linear_combination h / 2
  have nz (j) : b j - a 0 ≠ 0 := sub_ne_zero.mpr (by
    rw [← finish 1 j]
    exact avoids 1 0 (by decide) j 1)
  simp only [R,jordanCurves_aux_row,jordanCurves_aux_product,T,mul_eq_zero,
    jordanCurves_aux_nonzero,nz,or_self] at val

/-- Three pairwise disjoint relatively open subarcs for the argument in
Thomassen, Theorem 2.12. -/
private theorem jordanCurves_aux_patches {K : Set ℂ}
    (f : ↥K ≃ₜ ↥(sphere (0 : ℂ) 1)) :
    ∃ B : Fin 3 → Set ℂ, Pairwise (fun j l ↦ Disjoint (B j) (B l)) ∧
      ∀ j, B j ⊆ K ∧ IsPathConnected (B j) ∧
        ∀ A ⊆ K, K ⊆ closure A → (B j ∩ A).Nonempty := by
  let g : Circle ≃ₜ K := f.symm
  let W (j : Fin 3) := Set.Ioo (j.val : ℝ) (j.val + 1 : ℝ)
  let P (j : Fin 3) := g '' (Circle.exp '' W j)
  let B (j : Fin 3) := Subtype.val '' P j
  refine ⟨B,?_,?_⟩
  · intro j l diff
    refine Set.disjoint_left.mpr ?_
    rintro _ ⟨_,⟨_,⟨x,hx,rfl⟩,rfl⟩,rfl⟩ ⟨_,⟨_,⟨y,hy,rfl⟩,rfl⟩,eq⟩
    have small (i : Fin 3) : W i ⊆ Set.Icc 0 3 := by
      intro t ht
      have hi : (i.val : ℝ) ≤ 2 := by exact_mod_cast (show i.val ≤ 2 by omega)
      exact ⟨(Nat.cast_nonneg _).trans ht.1.le,by linarith [ht.2]⟩
    have e := Circle.exp_injOn_Icc (show 3 - (0 : ℝ) < 2*Real.pi by linarith [Real.two_le_pi])
      (small l hy) (small j hx) (g.injective (Subtype.ext eq))
    rcases lt_or_gt_of_ne diff with h|h
    · have le : (j.val : ℝ) + 1 ≤ l.val := by exact_mod_cast h
      linarith [hx.2,hy.1]
    have le : (l.val : ℝ) + 1 ≤ j.val := by exact_mod_cast h
    linarith [hx.1,hy.2]
  intro j
  have path : IsPathConnected (B j) :=
    (((convex_Ioo (j.val : ℝ) (j.val + 1 : ℝ)).isPathConnected (Set.nonempty_Ioo.mpr
      (by linarith))).image Circle.exp.continuous).image g.continuous |>.image continuous_subtype_val
  refine ⟨by rintro _ ⟨z,_,rfl⟩; exact z.property,path,?_⟩
  intro A sub dense
  have op : IsOpen (P j) := g.isOpenMap _
    (Circle.isCoveringMap_exp.isOpenMap _ isOpen_Ioo)
  obtain ⟨D,od,eq⟩ := isOpen_induced_iff.mp op
  obtain ⟨_,z,hz,rfl⟩ := path.nonempty
  obtain ⟨a,hd,ha⟩ := mem_closure_iff.mp (dense z.property) D od
    (show z ∈ Subtype.val ⁻¹' D by rwa [eq])
  exact ⟨a,⟨⟨a,sub ha⟩,eq ▸ (show (⟨a,sub ha⟩ : K) ∈ Subtype.val ⁻¹' D from hd),rfl⟩,ha⟩

private theorem jordanCurves_aux_reachPatch {U K B : Set ℂ} (op : IsOpen U)
    (con : IsConnected U) (bd : frontier U = K)
    (path : IsPathConnected B) (dense : ∀ A ⊆ K, K ⊆ closure A → (B ∩ A).Nonempty)
    {x y : ℂ} (hx : x ∈ U) (hy : y ∈ B) : JoinedIn (U ∪ B) x y := by
  obtain ⟨A,_,sub,cl,access⟩ := jordanCurves_aux_accessible op
  rw [bd] at sub cl
  obtain ⟨z,hb,ha⟩ := dense A sub cl
  obtain ⟨w,hw,seg⟩ := access z ha
  have left := (op.isConnected_iff_isPathConnected.mp con).joinedIn _ hx _ hw
  have line : JoinedIn (U ∪ B) w z := by
    have s : segment ℝ w z ⊆ U ∪ B :=
      (openSegment_subset_iff_segment_subset (.inl hw : w ∈ U ∪ B) (.inr hb : z ∈ U ∪ B)).mp
        (seg.trans Set.subset_union_left)
    exact ((convex_segment w z).isPathConnected ⟨w,left_mem_segment ℝ w z⟩).joinedIn
      _ (left_mem_segment ℝ w z) _ (right_mem_segment ℝ w z) |>.mono s
  exact (left.mono Set.subset_union_left).trans
    (line.trans ((path.joinedIn _ hb _ hy).mono Set.subset_union_right))

/-- Thomassen, Theorem 2.12, upper bound. The three connected regions
and three disjoint subarcs would realize the forbidden nine paths. -/
private theorem jordanCurves_aux_noThree {K : Set ℂ}
    (f : ↥K ≃ₜ ↥(sphere (0 : ℂ) 1)) (a : Fin 3 → ℂ) (mem : ∀ i, a i ∈ Kᶜ)
    (diff : Pairwise (fun i k ↦ connectedComponentIn Kᶜ (a i) ≠
      connectedComponentIn Kᶜ (a k))) : False := by
  let U i := connectedComponentIn Kᶜ (a i)
  have closed : IsClosed K := (isCompact_iff_compactSpace.mpr f.symm.compactSpace).isClosed
  have bd (i) : frontier (U i) = K := by
    obtain ⟨j,d⟩ := exists_ne i
    exact jordanCurves_aux_fullBoundary f (mem i) (mem j) (fun h ↦ diff d.symm
      (connectedComponentIn_eq h))
  obtain ⟨B,apart,patch⟩ := jordanCurves_aux_patches f
  choose b hb using fun j ↦ (patch j).2.1.nonempty
  have joined (i j) : JoinedIn (U i ∪ B j) (a i) (b j) :=
    jordanCurves_aux_reachPatch closed.isOpen_compl.connectedComponentIn
      (isConnected_connectedComponentIn_iff.mpr (mem i)) (bd i)
      (patch j).2.1 (patch j).2.2 (mem_connectedComponentIn (mem i)) (hb j)
  let P (i j) := (joined i j).somePath.toContinuousMap
  apply jordanCurves_aux_K33 a b P (fun i j ↦ (joined i j).somePath.source)
    (fun i j ↦ (joined i j).somePath.target)
  intro i k ik j l jl s t eq
  have h : P i j s ∈ U i ∪ B j := (joined i j).somePath_mem s
  have h' : P i j s ∈ U k ∪ B l := eq.symm ▸ (show P k l t ∈ U k ∪ B l from
    (joined k l).somePath_mem t)
  rcases h with u|v <;> rcases h' with w|z
  · exact diff ik ((connectedComponentIn_eq u).trans (connectedComponentIn_eq w).symm)
  · exact (connectedComponentIn_subset _ _ u) ((patch l).1 z)
  · exact (connectedComponentIn_subset _ _ w) ((patch j).1 v)
  exact Set.disjoint_left.mp (apart jl) v z

private theorem jordanCurves_aux_regions {K : Set ℂ}
    (f : ↥K ≃ₜ ↥(sphere (0 : ℂ) 1)) {x y : ℂ} (hx : x ∈ Kᶜ) (hy : y ∈ Kᶜ)
    (diff : y ∉ connectedComponentIn Kᶜ x) :
    ∃ U V : Set ℂ, IsOpen U ∧ IsOpen V ∧ IsConnected U ∧ IsConnected V ∧
      Disjoint U V ∧ frontier U = K ∧ frontier V = K ∧ Kᶜ = U ∪ V := by
  let F := connectedComponentIn Kᶜ
  have closed : IsClosed K := (isCompact_iff_compactSpace.mpr f.symm.compactSpace).isClosed
  have ne : F x ≠ F y := fun h ↦ diff (h.symm.subset (mem_connectedComponentIn hy))
  refine ⟨F x,F y,closed.isOpen_compl.connectedComponentIn,closed.isOpen_compl.connectedComponentIn,
    isConnected_connectedComponentIn_iff.mpr hx,isConnected_connectedComponentIn_iff.mpr hy,
    Set.disjoint_left.mpr (fun _ a b ↦ ne ((connectedComponentIn_eq a).trans
      (connectedComponentIn_eq b).symm)),jordanCurves_aux_fullBoundary f hx hy diff,
    jordanCurves_aux_fullBoundary f hy hx (fun h ↦ ne (connectedComponentIn_eq h).symm),
    Set.Subset.antisymm ?_ (Set.union_subset (connectedComponentIn_subset _ _)
      (connectedComponentIn_subset _ _))⟩
  intro z hz
  by_contra no
  have l : F x ≠ F z := fun h ↦ no (.inl (h.symm ▸ (show z ∈ F z from mem_connectedComponentIn hz)))
  have r : F y ≠ F z := fun h ↦ no (.inr (h.symm ▸ (show z ∈ F z from mem_connectedComponentIn hz)))
  apply jordanCurves_aux_noThree f ![x,y,z]
  · intro i
    fin_cases i
    · exact hx
    · exact hy
    exact hz
  intro i j h
  fin_cases i <;> fin_cases j <;>
    first | exact (h rfl).elim | exact ne | exact ne.symm | exact l | exact l.symm | exact r | exact r.symm

/-- Normalize the two supporting lines in Thomassen, Proposition 2.6.
A diameter pair of the compact curve gives supporting lines through 0
and 1 after a similarity. -/
private theorem jordanCurves_aux_supportLines {K : Set ℂ}
    (f : ↥K ≃ₜ ↥(sphere (0 : ℂ) 1)) :
    ∃ e : ℂ ≃ₜ ℂ, 0 ∈ e '' K ∧ 1 ∈ e '' K ∧
      ∀ z ∈ e '' K, 0 ≤ z.re ∧ z.re ≤ 1 ∧ |z.im| ≤ 1 := by
  have compact : IsCompact K := isCompact_iff_compactSpace.mpr f.symm.compactSpace
  let g : Circle ≃ₜ K := f.symm
  let x := g 1
  let y := g (-1)
  have ne : x.val ≠ y.val := by
    intro h
    have a : (1 : Circle) = -1 := g.injective (Subtype.ext h)
    have b : (1 : ℂ) = -1 := congrArg Subtype.val a
    norm_num at b
  obtain ⟨⟨p,q⟩,⟨hp,hq⟩,best⟩ := (compact.prod compact).exists_isMaxOn
    ⟨(x.val,y.val),x.property,y.property⟩ (f := fun z ↦ Dist.dist z.1 z.2) (by fun_prop)
  have upper (s t : ℂ) (a : s ∈ K) (b : t ∈ K) : ‖s-t‖ ≤ ‖q-p‖ := by
    rw [← dist_eq_norm,← dist_eq_norm,dist_comm q p]
    exact best (show (s,t) ∈ K ×ˢ K from ⟨a,b⟩)
  have pos : 0 < ‖q-p‖ :=
    (norm_pos_iff.mpr (sub_ne_zero.mpr ne)).trans_le (upper _ _ x.property y.property)
  have nz := norm_pos_iff.mp pos
  let e := (Homeomorph.addRight (-p)).trans (Homeomorph.mulRight₀ (q-p)⁻¹ (inv_ne_zero nz))
  have eq (z) : e z = (z-p)/(q-p) := by rw [div_eq_mul_inv,sub_eq_add_neg]; rfl
  refine ⟨e,⟨p,hp,by rw [eq,sub_self,zero_div]⟩,⟨q,hq,by rw [eq,div_self nz]⟩,?_⟩
  rintro _ ⟨z,hz,rfl⟩
  have a : ‖e z‖ ≤ 1 := by rw [eq,norm_div]; exact (div_le_one pos).mpr (upper _ _ hz hp)
  have b : ‖e z - 1‖ ≤ 1 := by
    rw [eq,div_sub_one nz,sub_sub_sub_cancel_right,norm_div]
    exact (div_le_one pos).mpr (upper _ _ hz hq)
  have l := (abs_le.mp ((abs_re_le_norm _).trans b)).1
  rw [sub_re,one_re] at l
  exact ⟨by linarith,(abs_le.mp ((abs_re_le_norm _).trans a)).2,(abs_im_le_norm _).trans a⟩

/-- A shortest interval on the middle vertical line between the two
subarcs has no curve point in its interior. -/
private theorem jordanCurves_aux_gap {A B : Set ℂ} (ca : IsCompact A) (cb : IsCompact B)
    (na : A.Nonempty) (nb : B.Nonempty) (dis : Disjoint A B) :
    ∃ u ∈ A, ∃ v ∈ B, u ≠ v ∧ Disjoint (openSegment ℝ u v) (A ∪ B) := by
  obtain ⟨⟨u,v⟩,⟨a,b⟩,best⟩ := (ca.prod cb).exists_isMinOn (na.prod nb)
    (f := fun z ↦ Dist.dist z.1 z.2) (by fun_prop)
  have ne : u ≠ v := fun e ↦ Set.disjoint_left.mp dis a (e.symm ▸ b)
  refine ⟨u,a,v,b,ne,Set.disjoint_left.mpr ?_⟩
  intro z hz mem
  have uv : u ∈ closedBall v (Dist.dist u v) := mem_closedBall.mpr le_rfl
  have vu : v ∈ closedBall u (Dist.dist u v) := mem_closedBall.mpr (dist_comm v u).le
  rcases mem with h|h
  · have lt := mem_ball.mp (openSegment_subset_ball_of_ne uv
      (mem_closedBall_self dist_nonneg) ne hz)
    exact lt.not_ge (best (show (z,v) ∈ A ×ˢ B from ⟨h,b⟩))
  have lt := mem_ball.mp (openSegment_subset_ball_of_ne (mem_closedBall_self dist_nonneg) vu ne hz)
  rw [dist_comm z u] at lt
  exact lt.not_ge (best (show (u,z) ∈ A ×ˢ B from ⟨a,h⟩))

/-- Cyclic parameter starting at the first supporting point, with the
parameter of the other supporting point strictly inside the interval. -/
private theorem jordanCurves_aux_cyclic {K : Set ℂ} (f : ↥K ≃ₜ ↥(sphere (0 : ℂ) 1))
    (h0 : 0 ∈ K) (h1 : 1 ∈ K) :
    ∃ (g : ℝ → ℂ) (a b c : ℝ), Continuous g ∧ a < b ∧ b < c ∧ g a = 0 ∧
      g b = 1 ∧ g c = 0 ∧ g '' Set.Icc a c = K ∧
      Set.InjOn g (Set.Ico a c) ∧ Set.InjOn g (Set.Ioc a c) := by
  let h : ↥K ≃ₜ Circle := f
  obtain ⟨a,ha⟩ := Circle.exp_surjective (h ⟨0,h0⟩)
  let g (t : ℝ) := (h.symm (Circle.exp t)).val
  have cg : Continuous g := continuous_subtype_val.comp (h.symm.continuous.comp Circle.exp.continuous)
  have ga : g a = 0 := by simp [g,ha]
  have gc : g (a + 2 * Real.pi) = 0 := by simp [g,ha]
  have range : g '' Set.Icc a (a + 2*Real.pi) = K := by
    refine Set.Subset.antisymm (by rintro _ ⟨t,_,rfl⟩; exact (h.symm (Circle.exp t)).property) ?_
    intro z hz
    have mem : h ⟨z,hz⟩ ∈ Circle.exp '' Set.Icc a (a+2*Real.pi) := by
      rw [Circle.periodic_exp.image_Icc (by positivity),Circle.exp_surjective.range_eq]
      trivial
    obtain ⟨t,ht,eq⟩ := mem
    exact ⟨t,ht,by simp [g,eq]⟩
  obtain ⟨b,⟨l,r⟩,gb⟩ := range.symm.subset h1
  have ab : a < b := l.lt_of_ne (fun e ↦ zero_ne_one (ga.symm.trans ((congrArg g e).trans gb)))
  have bc : b < a + 2*Real.pi := r.lt_of_ne (fun e ↦ one_ne_zero (gb.symm.trans ((congrArg g e).trans gc)))
  refine ⟨g,a,b,_,cg,ab,bc,ga,gb,gc,range,?_,?_⟩
  · exact fun _ x _ y e ↦ Circle.exp_injOn_Ico (by linarith : a + 2*Real.pi - a ≤ 2*Real.pi)
      x y (h.symm.injective (Subtype.ext e))
  exact fun _ x _ y e ↦ Circle.exp_injOn_Ioc (by linarith : a + 2*Real.pi - a ≤ 2*Real.pi)
    x y (h.symm.injective (Subtype.ext e))

private theorem jordanCurves_aux_middleLine {K : Set ℂ} {g : ℝ → ℂ} {a b c : ℝ}
    (cg : Continuous g) (ab : a < b) (bc : b < c) (ga : g a = 0) (gb : g b = 1)
    (gc : g c = 0) (range : g '' Set.Icc a c = K) (inj : Set.InjOn g (Set.Ico a c)) :
    ∃ s ∈ Set.Ioo a b, ∃ t ∈ Set.Ioo b c, (g s).re = 1/2 ∧ (g t).re = 1/2 ∧
      g s ≠ g t ∧ Disjoint (openSegment ℝ (g s) (g t)) K := by
  let L := {x : ℂ | x.re = 1/2}
  let A := g '' Set.Icc a b ∩ L
  let B := g '' Set.Icc b c ∩ L
  have cl : IsClosed L := isClosed_eq Complex.continuous_re continuous_const
  have re : Continuous (fun t ↦ (g t).re) := Complex.continuous_re.comp cg
  have na : A.Nonempty := by
    obtain ⟨s,hs,e⟩ := intermediate_value_Icc ab.le re.continuousOn
      (show (1/2 : ℝ) ∈ Set.Icc (g a).re (g b).re by rw [ga,gb]; norm_num)
    exact ⟨_,⟨s,hs,rfl⟩,e⟩
  have nb : B.Nonempty := by
    obtain ⟨t,ht,e⟩ := intermediate_value_Icc' bc.le re.continuousOn
      (show (1/2 : ℝ) ∈ Set.Icc (g c).re (g b).re by rw [gc,gb]; norm_num)
    exact ⟨_,⟨t,ht,rfl⟩,e⟩
  have trim {u v r : ℝ} (h : r ∈ Set.Icc u v) (l : g r ∈ L)
      (x : g u ∉ L) (y : g v ∉ L) : r ∈ Set.Ioo u v :=
    ⟨h.1.lt_of_ne (fun e ↦ x (e.symm ▸ l)),h.2.lt_of_ne (fun e ↦ y (e ▸ l))⟩
  have xa : g a ∉ L := by norm_num [ga,L]
  have xb : g b ∉ L := by norm_num [gb,L]
  have xc : g c ∉ L := by norm_num [gc,L]
  have dis : Disjoint A B := by
    apply Set.disjoint_left.mpr
    rintro _ ⟨⟨s,hs,rfl⟩,ls⟩ ⟨⟨t,ht,e⟩,lt⟩
    have i := trim hs ls xa xb
    have j := trim ht (e.symm ▸ lt) xb xc
    exact (i.2.trans j.1).ne' (inj ⟨(ab.trans j.1).le,j.2⟩ ⟨hs.1,i.2.trans bc⟩ e)
  obtain ⟨_,⟨⟨s,hs,rfl⟩,ls⟩,_,⟨⟨t,ht,rfl⟩,lt⟩,ne,d⟩ :=
    jordanCurves_aux_gap (A := A) (B := B) ((isCompact_Icc.image cg).inter_right cl)
      ((isCompact_Icc.image cg).inter_right cl) na nb dis
  refine ⟨s,trim hs ls xa xb,t,trim ht lt xb xc,ls,lt,ne,Set.disjoint_left.mpr ?_⟩
  intro z hz hK
  have line : z ∈ L := by
    obtain ⟨u,v,_,_,e,rfl⟩ := hz
    change (g s).re = 1/2 at ls
    change (g t).re = 1/2 at lt
    change (_ : ℂ).re = 1/2
    simp only [add_re,smul_re,smul_eq_mul,ls,lt]
    linarith
  apply Set.disjoint_left.mp d hz
  obtain ⟨r,hr,rfl⟩ := range.symm.subset hK
  rcases le_total r b with left|right
  · exact .inl ⟨⟨r,⟨hr.1,left⟩,rfl⟩,line⟩
  exact .inr ⟨⟨r,⟨right,hr.2⟩,rfl⟩,line⟩

/-- A quadrilateral of paths together with two chords on different
sides cannot have a path between those chords off the quadrilateral.
This is the K₃,₃ configuration in Thomassen, Proposition 2.6. -/
private theorem jordanCurves_aux_obstruction {K A B C D M E : Set ℂ} {u v q w : ℂ}
    (a : JoinedIn A 0 u) (b : JoinedIn B 0 v) (c : JoinedIn C 1 u) (d : JoinedIn D 1 v)
    (ak : A ⊆ K) (bk : B ⊆ K) (ck : C ⊆ K) (dk : D ⊆ K)
    (ad : Disjoint A D) (bc : Disjoint B C)
    (mk : Disjoint M K) (ek : Disjoint E K) (me : Disjoint M E)
    (l : JoinedIn (insert u M) q u) (r : JoinedIn (insert v M) q v)
    (s : JoinedIn (insert 0 E) 0 w) (t : JoinedIn (insert 1 E) 1 w)
    (p : JoinedIn Kᶜ q w) : False := by
  let H : Fin 3 → Fin 3 → Set ℂ :=
    ![![A,B,insert 0 E],![C,D,insert 1 E],![insert u M,insert v M,Kᶜ]]
  let X : Fin 3 → ℂ := ![0,1,q]
  let Y : Fin 3 → ℂ := ![u,v,w]
  have path (i j) : JoinedIn (H i j) (X i) (Y j) := by
    fin_cases i <;> fin_cases j
    · exact a
    · exact b
    · exact s
    · exact c
    · exact d
    · exact t
    · exact l
    · exact r
    exact p
  have avoid {S T L : Set ℂ} {x : ℂ} (st : Disjoint S T)
      (sk : S ⊆ K) (xt : x ∈ T) (lk : Disjoint L K) : Disjoint S (insert x L) := by
    refine Set.disjoint_left.mpr ?_
    rintro _ h (rfl|z)
    · exact Set.disjoint_left.mp st h xt
    exact Set.disjoint_left.mp lk z (sk h)
  have outside {x y : ℂ} (hx : x ∈ K) (hy : y ∈ K) (ne : x ≠ y) :
      Disjoint (insert x E) (insert y M) := by
    refine Set.disjoint_left.mpr ?_
    rintro _ (rfl|h) (eq|z)
    · exact ne eq
    · exact Set.disjoint_left.mp mk z hx
    · exact Set.disjoint_left.mp ek h (eq.symm ▸ hy)
    exact Set.disjoint_left.mp me z h
  have uK := ak a.target_mem
  have vK := bk b.target_mem
  have zero := ak a.source_mem
  have one := ck c.source_mem
  have e₁ := outside zero uK (fun e ↦ Set.disjoint_left.mp bc b.source_mem
    (e.symm ▸ c.target_mem))
  have e₂ := outside zero vK (fun e ↦ Set.disjoint_left.mp ad a.source_mem
    (e.symm ▸ d.target_mem))
  have e₃ := outside one uK (fun e ↦ Set.disjoint_left.mp ad (e.symm ▸ a.target_mem) d.source_mem)
  have e₄ := outside one vK (fun e ↦ Set.disjoint_left.mp bc (e.symm ▸ b.target_mem) c.source_mem)
  have upper (i k : Fin 3) (lt : i < k) (j n : Fin 3) (ne : j ≠ n) :
      Disjoint (H i j) (H k n) := by
    have parts (h : i < k) : i = 0 ∧ k = 1 ∨ i = 0 ∧ k = 2 ∨ i = 1 ∧ k = 2 := by omega
    have cols : j = 0 ∧ n = 1 ∨ j = 0 ∧ n = 2 ∨ j = 1 ∧ n = 0 ∨
        j = 1 ∧ n = 2 ∨ j = 2 ∧ n = 0 ∨ j = 2 ∧ n = 1 := by omega
    rcases parts lt with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
      rcases cols with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact ad
    · exact avoid ad ak d.source_mem ek
    · exact bc
    · exact avoid bc bk c.source_mem ek
    · exact (avoid bc.symm ck b.source_mem ek).symm
    · exact (avoid ad.symm dk a.source_mem ek).symm
    · exact avoid ad ak d.target_mem mk
    · exact disjoint_compl_right.mono_left ak
    · exact avoid bc bk c.target_mem mk
    · exact disjoint_compl_right.mono_left bk
    · exact e₁
    · exact e₂
    · exact avoid bc.symm ck b.target_mem mk
    · exact disjoint_compl_right.mono_left ck
    · exact avoid ad.symm dk a.target_mem mk
    · exact disjoint_compl_right.mono_left dk
    · exact e₃
    exact e₄
  apply jordanCurves_aux_K33 X Y (fun i j ↦ (path i j).somePath.toContinuousMap)
    (fun i j ↦ (path i j).somePath.source) (fun i j ↦ (path i j).somePath.target)
  intro i k ik j n jn u' v' eq
  have dis : Disjoint (H i j) (H k n) :=
    (lt_or_gt_of_ne ik).elim (fun h ↦ upper i k h j n jn) fun h ↦ (upper k i h n j jn.symm).symm
  exact Set.disjoint_left.mp dis ((path i j).somePath_mem u')
    (eq.symm ▸ (show (path k n).somePath.toContinuousMap v' ∈ H k n from
      (path k n).somePath_mem v'))

private theorem jordanCurves_aux_halfGap {u v q : ℂ} (hq : q ∈ openSegment ℝ u v) :
    JoinedIn (insert u (openSegment ℝ u v)) q u := by
  apply JoinedIn.of_segment_subset
  apply (openSegment_subset_iff_segment_subset (.inr hq : q ∈ insert u (openSegment ℝ u v))
    (.inl rfl : u ∈ insert u (openSegment ℝ u v))).mp
  obtain ⟨a,b,ha,hb,ab,rfl⟩ := hq
  rintro _ ⟨c,d,hc,hd,cd,rfl⟩
  exact .inr ⟨c*a+d,c*b,by positivity,by positivity,by nlinarith,by module⟩

/-- Route the exterior chord above the two supporting lines. -/
private theorem jordanCurves_aux_outerChord :
    let E := {z : ℂ | z.re < 0 ∨ 1 < z.re ∨ 1 < z.im}
    (2 * I) ∈ E ∧ JoinedIn (insert 0 E) 0 (2*I) ∧ JoinedIn (insert 1 E) 1 (2*I) := by
  intro E
  have top {x y : ℂ} (hx : x.im = 2) (hy : y.im = 2) : JoinedIn E x y := by
    apply JoinedIn.of_segment_subset
    rintro _ ⟨a,b,_,_,eq,rfl⟩
    right; right
    simp only [add_im,smul_im,smul_eq_mul,hx,hy]
    linarith
  have left : JoinedIn (insert 0 E) 0 (-1 + 2*I) := by
    apply JoinedIn.of_segment_subset
    rintro _ ⟨a,b,_,hb,eq,rfl⟩
    rcases hb.eq_or_lt with h|h
    · left; simp [← h]
    right; left
    simp [h]
  have right : JoinedIn (insert 1 E) 1 (2 + 2*I) := by
    apply JoinedIn.of_segment_subset
    rintro _ ⟨a,b,_,hb,eq,rfl⟩
    rcases hb.eq_or_lt with h|h
    · left; rw [← h,add_zero] at eq; simp [← h,eq]
    right; right; left
    simp
    linarith
  exact ⟨.inr (.inr (by norm_num)),left.trans
    ((top (by norm_num) (by norm_num)).mono (Set.subset_insert _ _)),
    right.trans ((top (by norm_num) (by norm_num)).mono (Set.subset_insert _ _))⟩

/-- Thomassen, Proposition 2.6. The midpoint of the interval on the
middle line cannot be joined off the curve to the exterior chord. -/
private theorem jordanCurves_aux_disconnect {K : Set ℂ} (f : ↥K ≃ₜ ↥(sphere (0 : ℂ) 1)) :
    ¬ IsPreconnected Kᶜ := by
  intro pre
  obtain ⟨e,h0,h1,bounds⟩ := jordanCurves_aux_supportLines f
  let L := e '' K
  have gL : ↥L ≃ₜ ↥(sphere (0 : ℂ) 1) := (e.image K).symm.trans f
  obtain ⟨g,a,b,c,cg,ab,bc,ga,gb,gc,range,i₀,i₁⟩ := jordanCurves_aux_cyclic gL h0 h1
  obtain ⟨s,⟨as',sb⟩,t,⟨bt,tc⟩,rs,rt,_,off⟩ :=
    jordanCurves_aux_middleLine cg ab bc ga gb gc range i₀
  let E := {z : ℂ | z.re < 0 ∨ 1 < z.re ∨ 1 < z.im}
  have ek : Disjoint E L := by
    apply Set.disjoint_left.mpr
    intro z hz h
    obtain ⟨x,y,w⟩ := bounds z h
    exact hz.elim x.not_gt fun d ↦ d.elim y.not_gt (abs_le.mp w).2.not_gt
  have me : Disjoint (openSegment ℝ (g s) (g t)) E := by
    apply Set.disjoint_left.mpr
    rintro _ ⟨u,v,hu,hv,eq,rfl⟩
    have ls := (abs_le.mp (bounds _ (range.subset ⟨s,⟨as'.le,(sb.trans bc).le⟩,rfl⟩)).2.2).2
    have lt := (abs_le.mp (bounds _ (range.subset ⟨t,⟨(ab.trans bt).le,tc.le⟩,rfl⟩)).2.2).2
    simp only [E,Set.mem_ofPred_eq,add_re,smul_re,add_im,smul_im,smul_eq_mul,rs,rt]
    push Not
    exact ⟨by linarith,by linarith,by nlinarith⟩
  obtain ⟨top,l,r⟩ := jordanCurves_aux_outerChord
  have pre' : IsPreconnected Lᶜ := by
    rw [show Lᶜ = e '' Kᶜ from (e.image_compl K).symm]
    exact pre.image _ e.continuous.continuousOn
  have op : IsOpen Lᶜ := (isCompact_iff_compactSpace.mpr gL.symm.compactSpace).isClosed.isOpen_compl
  have mid := midpoint_mem_openSegment (𝕜 := ℝ) (g s) (g t)
  have mid' : midpoint ℝ (g s) (g t) ∈ openSegment ℝ (g t) (g s) := by
    rw [openSegment_symm]; exact mid
  have left := jordanCurves_aux_halfGap mid
  have right := jordanCurves_aux_halfGap mid'
  rw [openSegment_symm ℝ (g t) (g s)] at right
  have con := op.isConnected_iff_isPathConnected.mp
    ⟨⟨_,off.subset_compl_right mid⟩,pre'⟩
  have join {u v} (uv : u < v) : JoinedIn (g '' Set.Icc u v) (g u) (g v) :=
    (((convex_Icc u v).isPathConnected ⟨_,Set.left_mem_Icc.mpr uv.le⟩).joinedIn u
      (Set.left_mem_Icc.mpr uv.le) v (Set.right_mem_Icc.mpr uv.le)).map cg.continuousOn
  have A := join as'
  have B := (join tc).symm
  have C := (join sb).symm
  have D := join bt
  rw [ga] at A
  rw [gc] at B
  rw [gb] at C D
  refine jordanCurves_aux_obstruction A B C D ?_ ?_ ?_ ?_ ?_ ?_ off ek me left right l r
    (con.joinedIn _ (off.subset_compl_right mid) _ (ek.subset_compl_right top))
  · exact (Set.image_mono (Set.Icc_subset_Icc le_rfl (sb.trans bc).le)).trans range.subset
  · exact (Set.image_mono (Set.Icc_subset_Icc (ab.trans bt).le le_rfl)).trans range.subset
  · exact (Set.image_mono (Set.Icc_subset_Icc as'.le bc.le)).trans range.subset
  · exact (Set.image_mono (Set.Icc_subset_Icc ab.le tc.le)).trans range.subset
  · apply Set.disjoint_left.mpr
    rintro _ ⟨x,hx,rfl⟩ ⟨y,hy,h⟩
    have lt := (hx.2.trans_lt sb).trans_le hy.1
    exact lt.ne' (i₀ ⟨ab.le.trans hy.1,hy.2.trans_lt tc⟩
      ⟨hx.1,(hx.2.trans_lt sb).trans bc⟩ h)
  apply Set.disjoint_left.mpr
  rintro _ ⟨x,hx,rfl⟩ ⟨y,hy,h⟩
  have lt := (hy.2.trans_lt bt).trans_le hx.1
  exact lt.ne (i₁ ⟨as'.trans_le hy.1,hy.2.trans bc.le⟩
    ⟨(ab.trans bt).trans_le hx.1,hx.2⟩ h)

theorem jordanCurves_aux_exterior {r : ℝ} (hr : 0 < r) :
    IsPreconnected (Metric.closedBall (0 : ℂ) r)ᶜ := by
  let f : ℝ × ℂ → ℂ := fun u ↦ u.1 • u.2
  have pre := (isPreconnected_Ioi (a := r)).prod
    (isPreconnected_sphere (by rw [Complex.rank_real_complex]; norm_num) (0 : ℂ) 1)
  have eq : f '' (Set.Ioi r ×ˢ Metric.sphere (0 : ℂ) 1) =
      (Metric.closedBall (0 : ℂ) r)ᶜ := by
    ext z
    simp only [Set.mem_compl_iff,Metric.mem_closedBall,dist_zero_right,not_le]
    constructor
    · rintro ⟨⟨a,w⟩,⟨ha,hw⟩,rfl⟩
      change r < a at ha
      have unit : ‖w‖ = 1 := by simpa [Metric.mem_sphere] using hw
      change r < ‖a • w‖
      rwa [norm_smul,unit,mul_one,Real.norm_eq_abs,abs_of_pos (hr.trans ha)]
    intro hz
    have nz := hr.trans hz
    refine ⟨(‖z‖,‖z‖⁻¹ • z),⟨hz,?_⟩,smul_inv_smul₀ nz.ne' z⟩
    change ‖z‖⁻¹ • z ∈ Metric.sphere (0 : ℂ) 1
    rw [Metric.mem_sphere,dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr nz),
      inv_mul_cancel₀ nz.ne']
  rw [← eq]
  exact pre.image f (show Continuous f by unfold f; fun_prop).continuousOn

/-- Thomassen, Theorem 2.12. The first region is bounded and the second
contains the exterior of every sufficiently large circle. -/
theorem jordanCurves_aux_jordan {K : Set ℂ} (f : ↥K ≃ₜ ↥(sphere (0 : ℂ) 1)) :
    ∃ U V : Set ℂ, IsOpen U ∧ IsOpen V ∧ IsConnected U ∧ IsConnected V ∧
      Disjoint U V ∧ frontier U = K ∧ frontier V = K ∧ Kᶜ = U ∪ V ∧
      ∃ r : ℝ, 0 < r ∧ K ⊆ closedBall 0 r ∧ (closedBall 0 r)ᶜ ⊆ V := by
  obtain ⟨d,bound⟩ := (Metric.isBounded_iff_subset_ball (0 : ℂ)).mp
    (isCompact_iff_compactSpace.mpr f.symm.compactSpace).isBounded
  let r := max d 1
  have hr : 0 < r := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have sub : K ⊆ closedBall 0 r := bound.trans
    ((ball_subset_ball (le_max_left _ _)).trans ball_subset_closedBall)
  obtain ⟨x,far⟩ := NormedField.exists_lt_norm ℂ r
  have hx : x ∈ Kᶜ := fun h ↦ far.not_ge (by simpa using sub h)
  have ex : ∃ y ∈ Kᶜ, y ∉ connectedComponentIn Kᶜ x := by
    by_contra! no
    apply jordanCurves_aux_disconnect f
    rw [Set.Subset.antisymm (show Kᶜ ⊆ connectedComponentIn Kᶜ x from fun _ ↦ no _)
      (connectedComponentIn_subset _ _)]
    exact isPreconnected_connectedComponentIn
  obtain ⟨y,hy,miss⟩ := ex
  obtain ⟨U,V,o,p,c,g,dis,h,k,eq⟩ := jordanCurves_aux_regions f hx hy miss
  have ext := (jordanCurves_aux_exterior hr).subset_or_subset o p dis
    ((Set.compl_subset_compl.mpr sub).trans eq.subset)
  rcases ext with l|l
  · exact ⟨V,U,p,o,g,c,dis.symm,k,h,eq.trans (Set.union_comm _ _),r,hr,sub,l⟩
  exact ⟨U,V,o,p,c,g,dis,h,k,eq,r,hr,sub,l⟩

/-- Thomassen, Lemmas 2.9 and 2.13. The union of two compact locally
path-connected sets has path-connected neighbourhoods, by taking the
quotient of their disjoint union. -/
private theorem jordanCurves_aux_unionLocal {A B : Set ℂ} (ca : IsCompact A) (cb : IsCompact B)
    (a : LocallyPathConnectedSpace A) (b : LocallyPathConnectedSpace B) :
    LocallyPathConnectedSpace ↥(A ∪ B) := by
  let _ := isCompact_iff_compactSpace.mp ca
  let _ := isCompact_iff_compactSpace.mp cb
  let l : A → ↥(A ∪ B) := fun z ↦ ⟨z,.inl z.property⟩
  let r : B → ↥(A ∪ B) := fun z ↦ ⟨z,.inr z.property⟩
  have cont : Continuous (Sum.elim l r) :=
    (show Continuous l by unfold l; fun_prop).sumElim (by unfold r; fun_prop)
  have surj : Surjective (Sum.elim l r) := by
    rintro ⟨z,h|h⟩
    · exact ⟨.inl ⟨z,h⟩,rfl⟩
    exact ⟨.inr ⟨z,h⟩,rfl⟩
  exact (cont.isClosedMap.isQuotientMap cont surj).locallyPathConnectedSpace

theorem jordanCurves_aux_curveLocal {A : Set ℂ}
    (f : ↥A ≃ₜ ↥(sphere (0 : ℂ) 1)) : LocallyPathConnectedSpace A := by
  let _ : LocallyPathConnectedSpace Circle :=
    (Circle.isCoveringMap_exp.isOpenMap.isQuotientMap
      Circle.exp.continuous Circle.exp_surjective).locallyPathConnectedSpace
  exact (show Circle ≃ₜ A from f.symm).locallyPathConnectedSpace

/-- Three different complementary regions of a locally path-connected
plane graph cannot share three frontier points. Indeed, the nine paths
to disjoint small neighbourhoods give the obstruction of Lemma 2.5. -/
private theorem jordanCurves_aux_common {H : Set ℂ} (loc : LocallyPathConnectedSpace H)
    (U : Fin 3 → Set ℂ) (op : ∀ i, IsOpen (U i)) (con : ∀ i, IsConnected (U i))
    (off : ∀ i, Disjoint (U i) H) (bd : ∀ i, frontier (U i) ⊆ H)
    (apart : Pairwise (fun i j ↦ Disjoint (U i) (U j))) :
    (⋂ i, frontier (U i)).Finite := by
  by_contra infinite
  let v := Set.Infinite.natEmbedding (⋂ i, frontier (U i)) infinite
  let z : Fin 3 → ℂ := fun j ↦ (v j.val).val
  have inj : Injective z := fun _ _ h ↦ Fin.ext (v.injective (Subtype.ext h))
  have mem (i j) : z j ∈ frontier (U i) := Set.mem_iInter.mp (v j.val).property i
  obtain ⟨W,w,dis⟩ := (Set.finite_range z).t2_separation
  let x (j : Fin 3) : H := ⟨z j,bd 0 (mem 0 j)⟩
  have patch (j) : ∃ T : Set H, IsOpen T ∧ x j ∈ T ∧ IsPathConnected T ∧
      T ⊆ Subtype.val ⁻¹' W (z j) := by
    obtain ⟨T,⟨o,h,c⟩,s⟩ := (isOpen_isPathConnected_basis (x j)).mem_iff.mp
      (((w (z j)).2.preimage continuous_subtype_val).mem_nhds
        (show x j ∈ Subtype.val ⁻¹' W (z j) from (w _).1))
    exact ⟨T,o,h,c,s⟩
  choose T ot mt ct st using patch
  let B (j) := Subtype.val '' T j
  have sub (j) : B j ⊆ H := by rintro _ ⟨u,_,rfl⟩; exact u.property
  have small (j) : B j ⊆ W (z j) := by rintro _ ⟨u,hu,rfl⟩; exact st _ hu
  choose a ha using fun i ↦ (con i).nonempty
  have reach (i j) : JoinedIn (U i ∪ B j) (a i) (z j) := by
    refine jordanCurves_aux_reachPatch (op i) (con i) rfl
      ((ct j).image continuous_subtype_val) ?_ (ha i) ⟨x j,mt j,rfl⟩
    intro A asub dense
    obtain ⟨D,od,eq⟩ := isOpen_induced_iff.mp (ot j)
    have h : z j ∈ D := show x j ∈ Subtype.val ⁻¹' D by rw [eq]; exact mt _
    obtain ⟨p,hp,pa⟩ := mem_closure_iff.mp (dense (mem i j)) D od h
    exact ⟨p,⟨⟨p,bd i (asub pa)⟩,by rw [← eq]; exact hp,rfl⟩,pa⟩
  let P (i j) := (reach i j).somePath.toContinuousMap
  apply jordanCurves_aux_K33 a z P (fun i j ↦ (reach i j).somePath.source)
    (fun i j ↦ (reach i j).somePath.target)
  intro i k ik j l jl s t eq
  have h : P i j s ∈ U i ∪ B j := (reach i j).somePath_mem s
  have g : P i j s ∈ U k ∪ B l := eq.symm ▸
    (show P k l t ∈ U k ∪ B l from (reach k l).somePath_mem t)
  rcases h with m|m <;> rcases g with n|n
  · exact Set.disjoint_left.mp (apart ik) m n
  · exact Set.disjoint_left.mp (off i) m (sub l n)
  · exact Set.disjoint_left.mp (off k) n (sub j m)
  exact Set.disjoint_left.mp
    (dis (Set.mem_range_self j) (Set.mem_range_self l) (inj.ne jl)) (small j m) (small l n)

def jordanCurves_aux_face (H U : Set ℂ) :=
  IsOpen U ∧ IsConnected U ∧ Disjoint U H ∧ frontier U ⊆ H

private theorem jordanCurves_aux_component {H : Set ℂ} (closed : IsClosed H)
    {x : ℂ} (hx : x ∈ Hᶜ) : jordanCurves_aux_face H (connectedComponentIn Hᶜ x) := by
  have op := closed.isOpen_compl.connectedComponentIn (x := x)
  refine ⟨op,isConnected_connectedComponentIn_iff.mpr hx,
    disjoint_compl_left.mono_left (connectedComponentIn_subset _ _),?_⟩
  intro z hz
  by_contra out
  have oz : IsOpen (connectedComponentIn Hᶜ z) := closed.isOpen_compl.connectedComponentIn
  obtain ⟨w,hw,h⟩ := mem_closure_iff.mp hz.1 _ oz (mem_connectedComponentIn out)
  apply hz.2
  rw [op.interior_eq,(connectedComponentIn_eq h).trans (connectedComponentIn_eq hw).symm]
  exact mem_connectedComponentIn out

theorem jordanCurves_aux_avoidFace {H U T : Set ℂ} (face : jordanCurves_aux_face H U)
    (pre : IsPreconnected T) (off : Disjoint T H) {z : ℂ} (hz : z ∈ T) (miss : z ∉ U) :
    Disjoint T U := by
  apply Set.disjoint_left.mpr
  intro x hx h
  have sub : closure U ∩ T ⊆ U := by
    rintro p ⟨p₁,p₂⟩
    rw [closure_eq_self_union_frontier] at p₁
    exact p₁.resolve_right fun m ↦ Set.disjoint_left.mp off p₂ (face.2.2.2 m)
  exact miss (pre.subset_of_closure_inter_subset face.1 ⟨x,hx,h⟩ sub hz)

private theorem jordanCurves_aux_threeFaces {H A B C : Set ℂ}
    (loc : LocallyPathConnectedSpace H)
    (a : jordanCurves_aux_face H A) (b : jordanCurves_aux_face H B)
    (c : jordanCurves_aux_face H C) (ab : Disjoint A B) (ac : Disjoint A C)
    (bc : Disjoint B C) : (frontier A ∩ frontier B ∩ frontier C).Finite := by
  let U : Fin 3 → Set ℂ := ![A,B,C]
  have face (i) : jordanCurves_aux_face H (U i) := by
    fin_cases i
    · exact a
    · exact b
    exact c
  have apart : Pairwise (fun i j ↦ Disjoint (U i) (U j)) := by
    intro i j h
    fin_cases i <;> fin_cases j <;>
      first | exact (h rfl).elim | exact ab | exact ab.symm | exact ac | exact ac.symm | exact bc | exact bc.symm
  apply (jordanCurves_aux_common loc U (fun i ↦ (face i).1) (fun i ↦ (face i).2.1)
    (fun i ↦ (face i).2.2.1) (fun i ↦ (face i).2.2.2) apart).subset
  rintro z ⟨⟨x,y⟩,w⟩
  apply Set.mem_iInter.mpr
  intro i
  fin_cases i
  · exact x
  · exact y
  exact w

/-- Completeness of the three regions in Lemma 2.13. Any additional
component would have finite boundary, since each of its boundary points
is shared with a pair of the known regions. -/
private theorem jordanCurves_aux_exhaust {H A B C : Set ℂ} (closed : IsClosed H)
    (loc : LocallyPathConnectedSpace H)
    (a : jordanCurves_aux_face H A) (b : jordanCurves_aux_face H B)
    (c : jordanCurves_aux_face H C) (ab : Disjoint A B) (ac : Disjoint A C)
    (bc : Disjoint B C)
    (cover : H ⊆ (frontier A ∩ frontier B) ∪ (frontier A ∩ frontier C) ∪
      (frontier B ∩ frontier C)) : Hᶜ ⊆ A ∪ B ∪ C := by
  intro x hx
  by_contra out
  let W := connectedComponentIn Hᶜ x
  have w : jordanCurves_aux_face H W := jordanCurves_aux_component closed hx
  have mem : x ∈ W := mem_connectedComponentIn hx
  have avoid := fun {U} (h : jordanCurves_aux_face H U) (miss : x ∉ U) ↦
    (jordanCurves_aux_avoidFace h w.2.1.2 w.2.2.1 mem miss).symm
  have aw := avoid a (fun m ↦ out (.inl (.inl m)))
  have bw := avoid b (fun m ↦ out (.inl (.inr m)))
  have cw := avoid c (fun m ↦ out (.inr m))
  have fin : (frontier W).Finite := by
    have h₁ := jordanCurves_aux_threeFaces loc a b w ab aw bw
    have h₂ := jordanCurves_aux_threeFaces loc a c w ac aw cw
    have h₃ := jordanCurves_aux_threeFaces loc b c w bc bw cw
    apply ((h₁.union h₂).union h₃).subset
    intro y hy
    rcases cover (w.2.2.2 hy) with (h|h)|h
    · exact .inl (.inl ⟨h,hy⟩)
    · exact .inl (.inr ⟨h,hy⟩)
    exact .inr ⟨h,hy⟩
  have pre := (fin.countable.isConnected_compl_of_one_lt_rank
    (by rw [Complex.rank_real_complex]; norm_num)).2
  have sub : (frontier W)ᶜ ⊆ W ∪ (closure W)ᶜ := by
    rw [w.1.frontier_eq]
    intro y hy
    by_cases h : y ∈ W
    · exact .inl h
    exact .inr fun m ↦ hy ⟨m,h⟩
  obtain ⟨z,hz⟩ := a.2.1.nonempty
  have no := Set.disjoint_left.mp (aw.closure_right a.1) hz
  obtain ⟨_,_,l,r⟩ := pre W (closure W)ᶜ w.1 isClosed_closure.isOpen_compl sub
    ⟨x,fun h ↦ hx (w.2.2.2 h),mem⟩ ⟨z,fun h ↦ no h.1,no⟩
  exact r (subset_closure l)

private theorem jordanCurves_aux_opposite {H K L V : Set ℂ} (h : H = K ∪ L)
    (curve : ↥L ≃ₜ ↥(sphere (0 : ℂ) 1)) (v : jordanCurves_aux_face H V)
    (front : frontier V = K) :
    ∃ U, jordanCurves_aux_face H U ∧ Disjoint U V ∧ frontier U = L := by
  obtain ⟨A,B,a,b,ca,cb,ab,fa,fb,cover,_⟩ := jordanCurves_aux_jordan curve
  have vl : V ⊆ Lᶜ := v.2.2.1.subset_compl_right.trans
    (Set.compl_subset_compl.mpr (Set.subset_union_right.trans h.symm.subset))
  have make (W : Set ℂ) (o : IsOpen W) (c : IsConnected W) (d : Disjoint W V)
      (eq : frontier W = L) : jordanCurves_aux_face H W := by
    have wk : Disjoint W K := by
      rw [← front]
      exact (d.closure_right o).mono_right frontier_subset_closure
    have wl : Disjoint W L := by
      rw [← eq,o.frontier_eq]
      exact Set.disjoint_left.mpr fun _ x m ↦ m.2 x
    rw [h]
    exact ⟨o,c,Set.disjoint_union_right.mpr ⟨wk,wl⟩,eq.subset.trans Set.subset_union_right⟩
  rcases v.2.1.2.subset_or_subset a b ab (vl.trans cover.subset) with va|vb
  · exact ⟨B,make B b cb (ab.symm.mono_right va) fb,ab.symm.mono_right va,fb⟩
  exact ⟨A,make A a ca (ab.mono_right vb) fa,ab.mono_right vb,fa⟩

/-- Thomassen, Lemma 2.13, with the three cycles specified by their
point sets. Each pair of cycles covers the graph. The third region V
is given, so the two remaining regions are the sides opposite V. -/
private theorem jordanCurves_aux_theta {H K L N V : Set ℂ}
    (h : H = K ∪ L) (g : H = K ∪ N) (e : H = L ∪ N) (ne : L ≠ N)
    (l : ↥L ≃ₜ ↥(sphere (0 : ℂ) 1)) (n : ↥N ≃ₜ ↥(sphere (0 : ℂ) 1))
    (v : jordanCurves_aux_face H V) (front : frontier V = K) :
    ∃ A B, jordanCurves_aux_face H A ∧ jordanCurves_aux_face H B ∧
      Disjoint A B ∧ Disjoint A V ∧ Disjoint B V ∧ frontier A = L ∧ frontier B = N ∧
      Hᶜ = A ∪ B ∪ V := by
  obtain ⟨A,a,av,al⟩ := jordanCurves_aux_opposite h l v front
  obtain ⟨B,b,bv,bn⟩ := jordanCurves_aux_opposite g n v front
  have ab : Disjoint A B := by
    by_contra no
    have eq : A = B := Set.Subset.antisymm
      (fun _ ha ↦ by
        by_contra out
        exact no (jordanCurves_aux_avoidFace b a.2.1.2 a.2.2.1 ha out))
      (fun _ hb ↦ by
        by_contra out
        exact no (jordanCurves_aux_avoidFace a b.2.1.2 b.2.2.1 hb out).symm)
    exact ne (al.symm.trans ((congrArg frontier eq).trans bn))
  have cl : IsCompact L := isCompact_iff_compactSpace.mpr l.symm.compactSpace
  have cn : IsCompact N := isCompact_iff_compactSpace.mpr n.symm.compactSpace
  have closed : IsClosed H := by rw [e]; exact (cl.union cn).isClosed
  have localH : LocallyPathConnectedSpace H := by
    rw [e]
    exact jordanCurves_aux_unionLocal cl cn
      (jordanCurves_aux_curveLocal l) (jordanCurves_aux_curveLocal n)
  refine ⟨A,B,a,b,ab,av,bv,al,bn,Set.Subset.antisymm
    (jordanCurves_aux_exhaust closed localH a b v ab av bv ?_)
    (Set.union_subset (Set.union_subset a.2.2.1.subset_compl_right
      b.2.2.1.subset_compl_right) v.2.2.1.subset_compl_right)⟩
  rw [al,bn,front]
  intro x hx
  rcases e.subset hx with hl|hn
  · rcases g.subset hx with hk|hn
    · exact .inl (.inr ⟨hl,hk⟩)
    exact .inl (.inl ⟨hl,hn⟩)
  rcases h.subset hx with hk|hl
  · exact .inr ⟨hn,hk⟩
  exact .inl (.inl ⟨hl,hn⟩)

def jordanCurves_aux_arc (A : Set ℂ) (x y : ℂ) :=
  ∃ P : _root_.Path x y, Injective P ∧ Set.range P = A

def jordanCurves_aux_curve (A : Set ℂ) :=
  Nonempty (↥A ≃ₜ ↥(sphere (0 : ℂ) 1))

private theorem jordanCurves_aux_loop {x : ℂ} (P : _root_.Path x x)
    (inj : Set.InjOn P.extend (Set.Ico 0 1)) : jordanCurves_aux_curve (Set.range P) := by
  let g := AddCircle.liftIco (1 : ℝ) 0 P.extend
  have gi : Injective g := by
    intro a b he
    apply (AddCircle.equivIco (1 : ℝ) 0).injective
    apply Subtype.ext
    have mem (z : AddCircle (1 : ℝ)) :
        (AddCircle.equivIco (1 : ℝ) 0 z).val ∈ Set.Ico 0 1 := by
      simpa using (AddCircle.equivIco (1 : ℝ) 0 z).property
    exact inj (mem a) (mem b) he
  have cg : Continuous g := AddCircle.liftIco_zero_continuous
    (by simp : P.extend 0 = P.extend 1) P.continuous_extend.continuousOn
  have range : Set.range g = Set.range P := by
    rw [← P.image_extend_of_subset Set.Subset.rfl]
    ext z
    constructor
    · rintro ⟨a,rfl⟩
      exact ⟨_,Set.Ico_subset_Icc_self (show (AddCircle.equivIco (1 : ℝ) 0 a).val ∈
        Set.Ico 0 1 by simpa using (AddCircle.equivIco (1 : ℝ) 0 a).property),rfl⟩
    rintro ⟨t,ht,rfl⟩
    have lift (s : ℝ) (h : s ∈ Set.Ico (0 : ℝ) 1) : P.extend s ∈ Set.range g :=
      ⟨s,AddCircle.liftIco_zero_coe_apply h⟩
    rcases ht.2.eq_or_lt with e|lt
    · rw [e,P.extend_one,← P.extend_zero]
      exact lift 0 ⟨le_rfl,zero_lt_one⟩
    exact lift t ⟨ht.1,lt⟩
  let e := Equiv.ofInjective g gi
  have ce : Continuous e := cg.subtype_mk _
  exact ⟨((Homeomorph.setCongr range.symm).trans ce.homeoOfEquivCompactToT2.symm).trans
    (AddCircle.homeomorphCircle (one_ne_zero : (1 : ℝ) ≠ 0))⟩

/-- Two simple arcs meeting only in their endpoints make one of the
cycles of Lemma 2.13. -/
theorem jordanCurves_aux_join {A B : Set ℂ} {x y : ℂ}
    (a : jordanCurves_aux_arc A x y) (b : jordanCurves_aux_arc B x y)
    (meet : A ∩ B ⊆ {x,y}) : jordanCurves_aux_curve (A ∪ B) := by
  obtain ⟨P,p,rfl⟩ := a
  obtain ⟨Q,q,rfl⟩ := b
  rw [← Q.symm_range,← _root_.Path.trans_range]
  apply jordanCurves_aux_loop
  have inj {u v : ℂ} (R : _root_.Path u v) (h : Injective R) :
      Set.InjOn R.extend (Set.Icc 0 1) := by
    intro s hs t ht eq
    rw [R.extend_apply hs,R.extend_apply ht] at eq
    exact congrArg Subtype.val (h eq)
  have second {t : ℝ} (ht : t ∈ Set.Ico (0 : ℝ) 1) (h : 1/2 < t) :
      1 - (2*t-1) ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith [ht.2],by linarith⟩
  have first {t : ℝ} (ht : t ∈ Set.Ico (0 : ℝ) 1) (h : t ≤ 1/2) :
      2*t ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [ht.1],by linarith⟩
  have cross {s t : ℝ} (hs : s ∈ Set.Ico (0 : ℝ) 1) (ht : t ∈ Set.Ico (0 : ℝ) 1)
      (l : s ≤ 1/2) (r : 1/2 < t)
      (e : (P.trans Q.symm).extend s = (P.trans Q.symm).extend t) : False := by
    rw [P.extend_trans_of_le_half Q.symm l,P.extend_trans_of_half_le Q.symm r.le,
      Q.extend_symm_apply] at e
    have hi := second ht r
    have h := Set.Ioo_subset_Icc_self hi
    have m : Q.extend (1 - (2*t-1)) ∈ Set.range P ∩ Set.range Q :=
      ⟨⟨⟨_,first hs l⟩,(P.extend_apply (first hs l)).symm.trans e⟩,⟨⟨_,h⟩,(Q.extend_apply h).symm⟩⟩
    rcases meet m with u|v
    · exact hi.1.ne' (inj Q q h (Set.left_mem_Icc.mpr zero_le_one) (u.trans Q.extend_zero.symm))
    exact hi.2.ne (inj Q q h (Set.right_mem_Icc.mpr zero_le_one)
      ((show _ = y from v).trans Q.extend_one.symm))
  intro s hs t ht eq
  rcases le_or_gt s (1/2) with l|l <;> rcases le_or_gt t (1/2) with r|r
  · rw [P.extend_trans_of_le_half Q.symm l,P.extend_trans_of_le_half Q.symm r] at eq
    linarith [inj P p (first hs l) (first ht r) eq]
  · exact (cross hs ht l r eq).elim
  · exact (cross ht hs r l eq.symm).elim
  rw [P.extend_trans_of_half_le Q.symm l.le,P.extend_trans_of_half_le Q.symm r.le,
    Q.extend_symm_apply,Q.extend_symm_apply] at eq
  linarith [inj Q q (Set.Ioo_subset_Icc_self (second hs l))
    (Set.Ioo_subset_Icc_self (second ht r)) eq]

/-- A bounded face whose frontier is one cycle. -/
def jordanCurves_aux_domain (U : Set ℂ) :=
  IsOpen U ∧ IsConnected U ∧ IsCompact (closure U) ∧ jordanCurves_aux_curve (frontier U)

theorem jordanCurves_aux_otherSide {U : Set ℂ} (dom : jordanCurves_aux_domain U) :
    IsOpen (closure U)ᶜ ∧ IsConnected (closure U)ᶜ ∧ frontier (closure U)ᶜ = frontier U := by
  obtain ⟨o,c,_,⟨f⟩⟩ := dom
  have face : jordanCurves_aux_face (frontier U) U :=
    ⟨o,c,Set.disjoint_left.mpr (fun _ h k ↦ k.2 (o.interior_eq.symm.subset h)),Set.Subset.rfl⟩
  obtain ⟨A,B,a,b,ca,cb,ab,fa,fb,eq,_⟩ := jordanCurves_aux_jordan f
  have either (S T : Set ℂ) (cs : IsConnected S) (st : Disjoint S T)
      (part : (frontier U)ᶜ = S ∪ T) (sub : U ⊆ S) : (closure U)ᶜ = T := by
    have su : S ⊆ U := by
      intro x hx
      by_contra m
      have h : S ⊆ (frontier U)ᶜ := Set.subset_union_left.trans part.symm.subset
      have d := jordanCurves_aux_avoidFace face cs.2 (disjoint_compl_left.mono_left h) hx m
      obtain ⟨z,hz⟩ := c.nonempty
      exact Set.disjoint_left.mp d (sub hz) hz
    rw [closure_eq_self_union_frontier,Set.compl_union,part,Set.Subset.antisymm sub su]
    exact Set.Subset.antisymm (fun _ h ↦ h.2.resolve_left h.1)
      fun _ h ↦ ⟨Set.disjoint_right.mp st h,.inr h⟩
  refine ⟨isClosed_closure.isOpen_compl,?_⟩
  have cover := face.2.2.1.subset_compl_right.trans eq.subset
  rcases c.2.subset_or_subset a b ab cover with h|h
  · rw [either _ _ ca ab eq h]
    exact ⟨cb,fb⟩
  rw [either _ _ cb ab.symm (eq.trans (Set.union_comm _ _)) h]
  exact ⟨ca,fa⟩

private theorem jordanCurves_aux_innerPoint {A : Set ℂ} {x y : ℂ}
    (a : jordanCurves_aux_arc A x y) : ∃ z ∈ A, z ∉ ({x,y} : Set ℂ) := by
  obtain ⟨P,p,rfl⟩ := a
  let t : unitInterval := ⟨1/2,by norm_num⟩
  refine ⟨P t,⟨t,rfl⟩,?_⟩
  rintro (h|h)
  · have e := congrArg Subtype.val (p (h.trans P.source.symm))
    norm_num [t] at e
  have e := congrArg Subtype.val (p ((show P t = y from h).trans P.target.symm))
  norm_num [t] at e

theorem jordanCurves_aux_arcEnds {A : Set ℂ} {x y : ℂ}
    (a : jordanCurves_aux_arc A x y) : ({x,y} : Set ℂ) ⊆ A := by
  obtain ⟨P,_,rfl⟩ := a
  rintro _ (rfl|rfl)
  · exact ⟨0,P.source⟩
  exact ⟨1,P.target⟩

/-- Thomassen, Lemma 2.13. A path added across a bounded face divides
it into two bounded faces with the indicated boundary cycles. -/
theorem jordanCurves_aux_crosscut {U A B P : Set ℂ} {x y : ℂ}
    (dom : jordanCurves_aux_domain U) (a : jordanCurves_aux_arc A x y)
    (b : jordanCurves_aux_arc B x y) (p : jordanCurves_aux_arc P x y)
    (edge : frontier U = A ∪ B) (meet : A ∩ B ⊆ {x,y}) (inside : P \ {x,y} ⊆ U) :
    ∃ S T, jordanCurves_aux_domain S ∧ jordanCurves_aux_domain T ∧
      frontier S = A ∪ P ∧ frontier T = B ∪ P ∧ Disjoint S T ∧
      U \ P = S ∪ T ∧ closure S ∪ closure T = closure U ∧ closure S ∩ closure T = P := by
  let H := frontier U ∪ P
  have uf : Disjoint U (frontier U) :=
    Set.disjoint_left.mpr (fun _ u h ↦ h.2 (dom.1.interior_eq.symm.subset u))
  have av : A ⊆ frontier U := Set.subset_union_left.trans edge.symm.subset
  have bv : B ⊆ frontier U := Set.subset_union_right.trans edge.symm.subset
  have cut : frontier U ∩ P ⊆ {x,y} := by
    rintro z ⟨hz,h⟩
    by_contra m
    exact Set.disjoint_left.mp uf (inside ⟨h,m⟩) hz
  have pc : P ⊆ closure U := by
    intro z hz
    by_cases h : z ∈ ({x,y} : Set ℂ)
    · exact frontier_subset_closure (av (jordanCurves_aux_arcEnds a h))
    exact subset_closure (inside ⟨hz,h⟩)
  have hp : H ⊆ closure U := Set.union_subset frontier_subset_closure pc
  obtain ⟨o,c,f⟩ := jordanCurves_aux_otherSide dom
  have outer : jordanCurves_aux_face H (closure U)ᶜ :=
    ⟨o,c,disjoint_compl_left.mono_right hp,f.subset.trans Set.subset_union_left⟩
  have ax := jordanCurves_aux_join a p ((Set.inter_subset_inter av Set.Subset.rfl).trans cut)
  have bx := jordanCurves_aux_join b p ((Set.inter_subset_inter bv Set.Subset.rfl).trans cut)
  have ne : A ∪ P ≠ B ∪ P := by
    obtain ⟨z,hz,no⟩ := jordanCurves_aux_innerPoint a
    intro eq
    rcases eq.subset (.inl hz) with bb|pp
    · exact no (meet ⟨hz,bb⟩)
    exact no (cut ⟨av hz,pp⟩)
  have first (D : Set ℂ) (s : D ⊆ frontier U) : H = frontier U ∪ (D ∪ P) := by
    rw [← Set.union_assoc,Set.union_eq_self_of_subset_right s]
  have both : H = (A ∪ P) ∪ (B ∪ P) := by unfold H; rw [edge]; ext; simp; tauto
  obtain ⟨S,T,hs,ht,st,so',to',sa,tb,cover⟩ := jordanCurves_aux_theta
    (first A av) (first B bv) both ne ax.some bx.some outer f
  have sub {W} (w : jordanCurves_aux_face H W) (d : Disjoint W (closure U)ᶜ) :
      W ⊆ U \ P := by
    intro z hz
    have off := Set.disjoint_left.mp w.2.2.1 hz
    have cl : z ∈ closure U := not_not.mp (Set.disjoint_left.mp d hz)
    rw [closure_eq_self_union_frontier] at cl
    exact ⟨cl.resolve_right (fun m ↦ off (.inl m)),fun m ↦ off (.inr m)⟩
  have split : U \ P = S ∪ T := by
    refine Set.Subset.antisymm ?_ (Set.union_subset (sub hs so') (sub ht to'))
    rintro z ⟨u,h⟩
    have zh : z ∈ Hᶜ := fun m ↦ m.elim (Set.disjoint_left.mp uf u) h
    exact (cover.subset zh).resolve_right (fun k ↦ k (subset_closure u))
  have compact {W} (w : jordanCurves_aux_face H W) (d : Disjoint W (closure U)ᶜ) :
      IsCompact (closure W) := dom.2.2.1.of_isClosed_subset isClosed_closure
        (closure_mono ((sub w d).trans Set.sdiff_subset))
  refine ⟨S,T,⟨hs.1,hs.2.1,compact hs so',sa.symm ▸ ax⟩,
    ⟨ht.1,ht.2.1,compact ht to',tb.symm ▸ bx⟩,sa,tb,st,split,?_,?_⟩
  · rw [closure_eq_self_union_frontier S,closure_eq_self_union_frontier T,sa,tb,
      closure_eq_self_union_frontier U,edge]
    have bd : P ⊆ U ∪ (A ∪ B) := by rw [← edge,← closure_eq_self_union_frontier]; exact pc
    grind
  rw [closure_eq_self_union_frontier S,closure_eq_self_union_frontier T,sa,tb]
  refine Set.Subset.antisymm ?_ (fun _ h ↦ ⟨.inr (.inr h),.inr (.inr h)⟩)
  rintro z ⟨m,n⟩
  rcases m with s|u|p'
  · rcases n with t|v|p'
    · exact (Set.disjoint_left.mp st s t).elim
    · exact (Set.disjoint_left.mp hs.2.2.1 s (.inl (bv v))).elim
    exact p'
  · rcases n with t|v|p'
    · exact (Set.disjoint_left.mp ht.2.2.1 t (.inl (av u))).elim
    · exact jordanCurves_aux_arcEnds p (meet ⟨u,v⟩)
    exact p'
  exact p'

theorem jordanCurves_aux_interval {g : ℝ → ℂ} {a b : ℝ}
    (cg : Continuous g) (lt : a < b) (inj : Set.InjOn g (Set.Icc a b)) :
    jordanCurves_aux_arc (g '' Set.Icc a b) (g a) (g b) := by
  let e := (iccHomeoI a b lt).symm
  let P : _root_.Path (g a) (g b) :=
    ⟨⟨fun s ↦ g (e s),cg.comp (continuous_subtype_val.comp e.continuous)⟩,
      by simp [e],by simp [e]⟩
  refine ⟨P,fun s t h ↦ e.injective (Subtype.ext (inj (e s).property (e t).property h)),?_⟩
  refine Set.Subset.antisymm ?_ ?_
  · rintro _ ⟨s,rfl⟩
    exact ⟨_,(e s).property,rfl⟩
  rintro _ ⟨s,hs,rfl⟩
  obtain ⟨t,ht⟩ := e.surjective ⟨s,hs⟩
  exact ⟨t,congrArg (fun i : Set.Icc a b ↦ g i.val) ht⟩

/-- Cutting the boundary cycle at the two ends of a new path. -/
theorem jordanCurves_aux_arcs {K : Set ℂ} (c : jordanCurves_aux_curve K)
    {x y : ℂ} (hx : x ∈ K) (hy : y ∈ K) (ne : x ≠ y) :
    ∃ A B, jordanCurves_aux_arc A x y ∧ jordanCurves_aux_arc B x y ∧
      K = A ∪ B ∧ A ∩ B ⊆ {x,y} := by
  let h : ↥K ≃ₜ Circle := c.some
  obtain ⟨a,ha⟩ := Circle.exp_surjective (h ⟨x,hx⟩)
  let g (t : ℝ) := (h.symm (Circle.exp t)).val
  let d := a + 2 * Real.pi
  have cg : Continuous g := continuous_subtype_val.comp (h.symm.continuous.comp Circle.exp.continuous)
  have ga : g a = x := by simp [g,ha]
  have gd : g d = x := by simp [g,d,ha]
  have ran : g '' Set.Icc a d = K := by
    refine Set.Subset.antisymm (by rintro _ ⟨t,_,rfl⟩; exact (h.symm (Circle.exp t)).property) ?_
    intro z hz
    have mem : h ⟨z,hz⟩ ∈ Circle.exp '' Set.Icc a (a+2*Real.pi) := by
      rw [Circle.periodic_exp.image_Icc (by positivity),Circle.exp_surjective.range_eq]
      trivial
    obtain ⟨t,ht,eq⟩ := mem
    exact ⟨t,ht,by simp [g,eq]⟩
  obtain ⟨b,⟨l,r⟩,gb⟩ := ran.symm.subset hy
  have ab := l.lt_of_ne (fun e ↦ ne (ga.symm.trans ((congrArg g e).trans gb)))
  have bd := r.lt_of_ne (fun e ↦ ne.symm (gb.symm.trans ((congrArg g e).trans gd)))
  have inject {s t : ℝ} (lt : t - s < 2 * Real.pi) : Set.InjOn g (Set.Icc s t) :=
    fun _ u _ v eq ↦ Circle.exp_injOn_Icc lt u v (h.symm.injective (Subtype.ext eq))
  have p := jordanCurves_aux_interval cg ab (inject (by unfold d at bd; linarith))
  have q := jordanCurves_aux_interval cg bd (inject (by unfold d; linarith))
  rw [ga,gb] at p
  rw [gb,gd] at q
  obtain ⟨Q,iq,rq⟩ := q
  refine ⟨_,_,p,⟨Q.symm,fun u v eq ↦ unitInterval.symm_inj.mp (iq eq),
    Q.symm_range.trans rq⟩,?_,?_⟩
  · rw [← Set.image_union,Set.Icc_union_Icc_eq_Icc ab.le bd.le,ran]
  rintro _ ⟨⟨s,hs,rfl⟩,t,ht,eq⟩
  rcases hs.1.eq_or_lt with e | e
  · exact .inl ((congrArg g e.symm).trans ga)
  have st := inject (show d - s < 2 * Real.pi by unfold d; linarith)
    ⟨hs.2.trans ht.1,ht.2⟩ ⟨le_rfl,hs.2.trans r⟩ eq
  exact .inr ((congrArg g (le_antisymm hs.2 (st ▸ ht.1))).trans gb)

/-- Thomassen, Lemma 2.13, in the form used at each step of Theorem 3.1. -/
theorem jordanCurves_aux_split {U P : Set ℂ} (dom : jordanCurves_aux_domain U)
    {x y : ℂ} (hx : x ∈ frontier U) (hy : y ∈ frontier U) (ne : x ≠ y)
    (p : jordanCurves_aux_arc P x y) (inside : P \ {x,y} ⊆ U) :
    ∃ S T, jordanCurves_aux_domain S ∧ jordanCurves_aux_domain T ∧
      P ⊆ frontier S ∧ P ⊆ frontier T ∧ Disjoint S T ∧
      U \ P = S ∪ T ∧ closure S ∪ closure T = closure U ∧ closure S ∩ closure T = P := by
  obtain ⟨A,B,a,b,e,m⟩ := jordanCurves_aux_arcs dom.2.2.2 hx hy ne
  obtain ⟨S,T,s,t,fs,ft,d,u,c,i⟩ := jordanCurves_aux_crosscut dom a b p e m inside
  exact ⟨S,T,s,t,by rw [fs]; exact Set.subset_union_right,
    by rw [ft]; exact Set.subset_union_right,d,u,c,i⟩

/-- Each component of a grid line inside an open bounded face is an
open interval. Its closure is a path with just its ends on the cycle. -/
private theorem jordanCurves_aux_intervalComponent {W : Set ℝ} (o : IsOpen W)
    (c : IsCompact (closure W)) {r : ℝ} (hr : r ∈ W) :
    ∃ a b : ℝ, a < b ∧ connectedComponentIn W r = Set.Ioo a b ∧
      a ∉ W ∧ b ∉ W := by
  let D := connectedComponentIn W r
  have rd : r ∈ D := mem_connectedComponentIn hr
  have op : IsOpen D := o.connectedComponentIn
  have sub : D ⊆ W := connectedComponentIn_subset _ _
  have cp := c.of_isClosed_subset isClosed_closure (closure_mono sub)
  obtain ⟨a,ha⟩ := cp.exists_isLeast ⟨r,subset_closure rd⟩
  obtain ⟨b,hb⟩ := cp.exists_isGreatest ⟨r,subset_closure rd⟩
  have bd : D ⊆ Set.Ioo a b := by
    rw [← interior_Icc]
    exact interior_maximal (fun _ h ↦ ⟨ha.2 (subset_closure h),hb.2 (subset_closure h)⟩) op
  have inc : Set.Ioo a b ⊆ D := by
    intro z hz
    obtain ⟨u,hu,ud⟩ := mem_closure_iff.mp ha.1 _ isOpen_Iio hz.1
    obtain ⟨v,hv,vd⟩ := mem_closure_iff.mp hb.1 _ isOpen_Ioi hz.2
    exact (show IsPreconnected D from isPreconnected_connectedComponentIn).Icc_subset
      ud vd ⟨le_of_lt hu,le_of_lt hv⟩
  have endpt {x} (h : x ∈ closure D) (out : x ∉ Set.Ioo a b) : x ∉ W := by
    intro xw
    obtain ⟨w,hw,wd⟩ := mem_closure_iff.mp h _ o.connectedComponentIn (mem_connectedComponentIn xw)
    apply out
    apply bd
    unfold D
    rw [(connectedComponentIn_eq wd).trans (connectedComponentIn_eq hw).symm]
    exact mem_connectedComponentIn xw
  exact ⟨a,b,(bd rd).1.trans (bd rd).2,Set.Subset.antisymm bd inc,
    endpt ha.1 (by simp),endpt hb.1 (by simp)⟩

/-- The two coordinates of a square grid, with the normal coordinate first. -/
structure jordanCurves_aux_grid where
  f : ℂ →L[ℝ] ℝ
  h : ℂ →L[ℝ] ℝ
  g : ℝ → ℝ → ℂ
  cont : ∀ a, Continuous (g a)
  vary : ∀ r, Continuous (fun a ↦ g a r)
  fg : ∀ a r, f (g a r) = a
  hg : ∀ a r, h (g a r) = r
  inv : ∀ z, g (f z) (h z) = z

def jordanCurves_aux_chord (U : Set ℂ) (L : jordanCurves_aux_grid)
    (t : ℝ) (P : Set ℂ) :=
  ∃ a b : ℝ, a < b ∧ P = L.g t '' Set.Icc a b ∧
    L.g t a ∈ frontier U ∧ L.g t b ∈ frontier U ∧ L.g t '' Set.Ioo a b ⊆ U

theorem jordanCurves_aux_line {U : Set ℂ} (dom : jordanCurves_aux_domain U)
    (L : jordanCurves_aux_grid) {t : ℝ} {z : ℂ} (hz : z ∈ U) (eq : L.f z = t) :
    ∃ P, jordanCurves_aux_chord U L t P ∧ z ∈ P := by
  let W := L.g t ⁻¹' U
  have op : IsOpen W := dom.1.preimage (L.cont t)
  have bd : W ⊆ L.h '' closure U := fun r hr ↦ ⟨_,subset_closure hr,L.hg t r⟩
  have compact := dom.2.2.1.image L.h.continuous
  have cp := compact.of_isClosed_subset isClosed_closure (closure_minimal bd compact.isClosed)
  have e : L.g t (L.h z) = z := eq ▸ L.inv z
  have mem : L.h z ∈ W := show L.g t (L.h z) ∈ U from e.symm ▸ hz
  obtain ⟨a,b,lt,cc,ha,hb⟩ := jordanCurves_aux_intervalComponent op cp mem
  have sub : Set.Ioo a b ⊆ W := cc.symm.subset.trans (connectedComponentIn_subset _ _)
  have cover : L.g t '' Set.Ioo a b ⊆ U := Set.image_subset_iff.mpr sub
  have cl : L.g t '' Set.Icc a b ⊆ closure U := by
    rw [← closure_Ioo lt.ne]
    exact (image_closure_subset_closure_image (L.cont t)).trans (closure_mono cover)
  have endpt {r : ℝ} (h : r ∈ Set.Icc a b) (out : r ∉ W) : L.g t r ∈ frontier U := by
    rw [dom.1.frontier_eq]
    exact ⟨cl ⟨r,h,rfl⟩,out⟩
  exact ⟨_,⟨a,b,lt,rfl,endpt (Set.left_mem_Icc.mpr lt.le) ha,
    endpt (Set.right_mem_Icc.mpr lt.le) hb,cover⟩,
    _,Set.Ioo_subset_Icc_self (cc.subset (mem_connectedComponentIn mem)),e⟩

theorem jordanCurves_aux_chordData {U P : Set ℂ} {L : jordanCurves_aux_grid}
    {t : ℝ} (p : jordanCurves_aux_chord U L t P) :
    P ⊆ {z | L.f z = t} ∧ ∃ x y, x ∈ frontier U ∧ y ∈ frontier U ∧ x ≠ y ∧
      jordanCurves_aux_arc P x y ∧ P \ {x,y} ⊆ U ∧ IsPreconnected (P \ {x,y}) := by
  obtain ⟨a,b,lt,rfl,ha,hb,inside⟩ := p
  have inj : Injective (L.g t) := Function.LeftInverse.injective (g := L.h) (L.hg t)
  have eq : (L.g t '' Set.Icc a b) \ {L.g t a,L.g t b} = L.g t '' Set.Ioo a b := by
    ext z
    constructor
    · rintro ⟨⟨r,hr,rfl⟩,out⟩
      exact ⟨r,⟨hr.1.lt_of_ne (fun h ↦ out (.inl (congrArg _ h.symm))),
        hr.2.lt_of_ne (fun h ↦ out (.inr (congrArg _ h)))⟩,rfl⟩
    rintro ⟨r,hr,rfl⟩
    exact ⟨⟨r,Set.Ioo_subset_Icc_self hr,rfl⟩,fun h ↦
      h.elim (fun e ↦ hr.1.ne' (inj e)) (fun e ↦ hr.2.ne (inj e))⟩
  refine ⟨?_,_,_,ha,hb,inj.ne lt.ne,jordanCurves_aux_interval (L.cont t) lt inj.injOn,?_⟩
  · rintro _ ⟨r,_,rfl⟩
    exact L.fg _ _
  rw [eq]
  exact ⟨inside,isPreconnected_Ioo.image _ (L.cont t).continuousOn⟩

private theorem jordanCurves_aux_componentEdge {U : Set ℂ} (o : IsOpen U) {x : ℂ}
    (h : x ∈ U) : frontier (connectedComponentIn U x) ⊆ Uᶜ := by
  have f := jordanCurves_aux_component o.isClosed_compl (show x ∈ Uᶜᶜ from fun k ↦ k h)
  rw [compl_compl] at f
  exact f.2.2.2

/-- On the side of a grid line reached from x, a whole half-ball at
each contact belongs to the same component. -/
theorem jordanCurves_aux_left {U : Set ℂ} (o : IsOpen U)
    (L : jordanCurves_aux_grid) (t : ℝ) (x : ℂ) :
    let C := connectedComponentIn (U ∩ {w | L.f w < t}) x
    ∀ z ∈ U ∩ closure C, ∃ r : ℝ, 0 < r ∧ ball z r ⊆ U ∧
      ball z r ∩ {w | L.f w < t} ⊆ C ∧ ball z r ∩ {w | L.f w = t} ⊆ closure C := by
  intro C z hz
  obtain ⟨r,pos,sub⟩ := Metric.isOpen_iff.mp o z hz.1
  have lin : IsLinearMap ℝ L.f := ⟨map_add L.f,map_smul L.f⟩
  have pre := ((convex_ball z r).inter (convex_halfSpace_lt lin t)).isPreconnected
  obtain ⟨w,wb,wc⟩ := mem_closure_iff.mp hz.2 _ isOpen_ball (mem_ball_self pos)
  have lower : ball z r ∩ {w | L.f w < t} ⊆ C := by
    unfold C
    rw [connectedComponentIn_eq wc]
    exact pre.subset_connectedComponentIn ⟨wb,(connectedComponentIn_subset _ _ wc).2⟩
      (Set.inter_subset_inter sub Set.Subset.rfl)
  refine ⟨r,pos,sub,lower,?_⟩
  rintro p ⟨pb,pe⟩
  change L.f p = t at pe
  have e : L.g t (L.h p) = p := pe ▸ L.inv p
  have cl : t ∈ closure (Set.Iio t) := by simp [closure_Iio]
  apply _root_.mem_closure_iff.mpr
  intro W ow pw
  obtain ⟨u,hu,lt⟩ := mem_closure_iff.mp cl _ ((ow.inter isOpen_ball).preimage (L.vary (L.h p)))
    (show L.g t (L.h p) ∈ W ∩ ball z r by rwa [e,Set.mem_inter_iff,and_iff_right pw])
  exact ⟨_,hu.1,lower ⟨hu.2,show L.f (L.g u (L.h p)) < t by rw [L.fg]; exact lt⟩⟩

theorem jordanCurves_aux_contact {U : Set ℂ} (dom : jordanCurves_aux_domain U)
    (L : jordanCurves_aux_grid) {t : ℝ} {x y : ℂ}
    (hx : x ∈ U) (hy : y ∈ U) (lt : L.f x < t) (gt : t < L.f y) :
    let C := connectedComponentIn (U ∩ {w | L.f w < t}) x
    let D := connectedComponentIn (U \ closure C) y
    x ∈ C ∧ y ∈ D ∧ ∃ z ∈ U, L.f z = t ∧ z ∈ closure C ∩ closure D := by
  intro C D
  have xx : x ∈ U ∩ {w | L.f w < t} := ⟨hx,lt⟩
  have xc : x ∈ C := mem_connectedComponentIn xx
  have upper : closure C ⊆ {w | L.f w ≤ t} :=
    closure_minimal (fun w h ↦ show L.f w ≤ t from le_of_lt (connectedComponentIn_subset _ _ h).2)
      (isClosed_le L.f.continuous continuous_const)
  have yy : y ∈ U \ closure C := ⟨hy,fun h ↦ gt.not_ge (upper h)⟩
  have yd : y ∈ D := mem_connectedComponentIn yy
  have op : IsOpen (U \ closure C) := dom.1.sdiff isClosed_closure
  have edge : (U ∩ frontier D).Nonempty := by
    by_contra h
    have total : U ⊆ D := dom.2.1.2.subset_of_closure_inter_subset op.connectedComponentIn
      ⟨y,hy,yd⟩ (by
        rintro w ⟨a,b⟩
        rw [closure_eq_self_union_frontier] at a
        exact a.resolve_right (fun k ↦ h ⟨w,b,k⟩))
    exact (connectedComponentIn_subset _ _ (total hx)).2 (subset_closure xc)
  obtain ⟨z,zu,zd⟩ := edge
  have zc : z ∈ closure C := by
    by_contra miss
    exact jordanCurves_aux_componentEdge op yy zd ⟨zu,miss⟩
  have oc : IsOpen (U ∩ {w | L.f w < t}) := dom.1.inter (isOpen_lt L.f.continuous continuous_const)
  have out : z ∉ C := by
    intro h
    obtain ⟨w,wc,wd⟩ := mem_closure_iff.mp zd.1 _ oc.connectedComponentIn h
    exact (connectedComponentIn_subset _ _ wd).2 (subset_closure wc)
  refine ⟨xc,yd,z,zu,le_antisymm (upper zc) (le_of_not_gt ?_),zc,zd.1⟩
  intro l
  apply jordanCurves_aux_componentEdge oc xx _ ⟨zu,l⟩
  exact ⟨zc,fun m ↦ out (interior_subset m)⟩

theorem jordanCurves_aux_fullContact {U P : Set ℂ} (o : IsOpen U)
    {L : jordanCurves_aux_grid} {t : ℝ} (p : jordanCurves_aux_chord U L t P)
    (x : ℂ) :
    let C := connectedComponentIn (U ∩ {w | L.f w < t}) x
    ∀ z ∈ U ∩ P, z ∈ closure C → U ∩ P ⊆ closure C := by
  intro C z hz c
  obtain ⟨line,a,b,ha,hb,_,_,sub,pre⟩ := jordanCurves_aux_chordData p
  have inc : U ∩ P ⊆ P \ {a,b} := by
    rintro w ⟨wu,wp⟩
    refine ⟨wp,?_⟩
    rw [o.frontier_eq] at ha hb
    rintro (rfl|rfl)
    · exact ha.2 wu
    exact hb.2 wu
  let V := {w | L.f w = t}ᶜ ∪ closure C
  have here {w} (h : w ∈ U ∩ closure C) : w ∈ interior V := by
    obtain ⟨r,pos,_,_,k⟩ := jordanCurves_aux_left o L t x w h
    exact interior_maximal (s := V) (t := ball w r) (fun u hu ↦ or_iff_not_imp_left.mpr
      fun m ↦ k ⟨hu,not_not.mp m⟩) isOpen_ball (mem_ball_self pos)
  have cov : P \ {a,b} ⊆ interior V ∪ (closure C)ᶜ := fun w h ↦
    or_iff_not_imp_right.mpr fun m ↦ here ⟨sub h,not_not.mp m⟩
  intro w hw
  by_contra out
  obtain ⟨u,hu,hv,off⟩ := pre _ _ isOpen_interior isClosed_closure.isOpen_compl cov
    ⟨z,inc hz,here ⟨hz.1,c⟩⟩ ⟨w,inc hw,out⟩
  exact off ((interior_subset hv).resolve_left fun e ↦ e (line hu.1))

end
end Disk
end GroupOptimization.DeltaModularIP
end
