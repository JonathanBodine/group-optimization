import GroupOptimization.GroupConstrainedIP.Programs.InputSize
import GroupOptimization.Graphic.RationalWalks
import GroupOptimization.Graphic.NumberProgram
import GroupOptimization.TU.NetworkMatrices
import GroupOptimization.GroupConstrainedIP.Lemmas.Displacement.IntegralPoint
import GroupOptimization.Balls.Stops
import Challenges.GroupConstrainedIP.Lemmas.PackingData
import Challenges.GroupConstrainedIP.Lemmas.BallData

noncomputable section

namespace GroupOptimization

/-!
## Routing in the lift for Claim F.A

The construction needs a minimum-cost family of disjoint paths between two
sets of lifted vertices. First we give the indexing and flow operations,
then the cycle decomposition and the reduction to a bounded network LP.
-/

namespace disjointPathsForBatch_aux_Routing

open Polyhedra Graphic

variable {n m e d : ℕ} {A : Type*}

@[simp] private theorem disjointPathsForBatch_aux_different (i : Fin n) (j : Fin m) :
    i.castAdd m ≠ j.natAdd n := fun h ↦ by
  have := congrArg Fin.val h
  simp at this
  omega

@[simp] private theorem disjointPathsForBatch_aux_different' (i : Fin n) (j : Fin m) :
    j.natAdd n ≠ i.castAdd m := (disjointPathsForBatch_aux_different i j).symm

def pad (c : IP.Fractions e) (d : ℕ) : IP.Fractions (e+d) where
  num := Fin.append c.num 0
  den := Fin.append c.den 1
  pos := by
    intro i
    induction i using Fin.addCases
    · simpa using c.pos _
    simp

@[simp] private theorem disjointPathsForBatch_aux_pad_val (c : IP.Fractions e) (d : ℕ) :
    (pad c d).val = Fin.append c.val 0 := by
  funext i
  induction i using Fin.addCases <;> simp [IP.Fractions.val,pad]

variable [AddCommGroup A]

@[simp] private theorem disjointPathsForBatch_aux_send_ll (a : Fin e → Fin n) (x : Fin e → A) (u : Fin n) :
    send (fun i ↦ (a i).castAdd m) x (u.castAdd m) = send a x u := by
  simp [send_apply]

@[simp] private theorem disjointPathsForBatch_aux_send_lr (a : Fin e → Fin n) (x : Fin e → A) (u : Fin m) :
    send (fun i ↦ (a i).castAdd m) x (u.natAdd n) = 0 := by
  simp [send_apply]

@[simp] private theorem disjointPathsForBatch_aux_send_rl (a : Fin e → Fin m) (x : Fin e → A) (u : Fin n) :
    send (fun i ↦ (a i).natAdd n) x (u.castAdd m) = 0 := by
  simp [send_apply]

@[simp] private theorem disjointPathsForBatch_aux_send_rr (a : Fin e → Fin m) (x : Fin e → A) (u : Fin m) :
    send (fun i ↦ (a i).natAdd n) x (u.natAdd n) = send a x u := by
  simp [send_apply]

structure Flow (n e : ℕ) where
  tail : Fin e → Fin n
  head : Fin e → Fin n
  lo : Fin e → ℤ
  hi : Fin e → ℤ
  balance : Fin n → ℤ

namespace Flow

variable (F : Flow n e)

def Relaxed (x : Vec ℚ e) : Prop :=
  boundary F.tail F.head x = intVec ℚ F.balance ∧
    (∀ i, (F.lo i : ℚ) ≤ x i) ∧ ∀ i, x i ≤ (F.hi i : ℚ)

end Flow

end disjointPathsForBatch_aux_Routing

namespace GroupSFM.Machine.Run

open disjointPathsForBatch_aux_Routing Graphic Polyhedra

variable {Ω : Type*} {E : Env Ω} {e d n m : Ω → ℕ}

private theorem disjointPathsForBatch_aux_appendEndpoints {a : ∀ i, Fin (e i) → Fin (n i)} {b : ∀ i, Fin (d i) → Fin (n i)}
    (ha : SP E (fun i ↦ .vec (e i) fun j ↦ .idx (a i j)))
    (hb : SP E (fun i ↦ .vec (d i) fun j ↦ .idx (b i j))) :
    SP E (fun i ↦ .vec (e i+d i) fun j ↦ .idx (Fin.append (a i) (b i) j).val) := by
  exact (Run.concat (U := fun i ↦ Fin (n i)) (encode := fun _ a ↦ .idx a) (x := a) (y := b) ha hb)

private theorem disjointPathsForBatch_aux_shiftEndpoints {a : ∀ i, Fin (e i) → Fin (m i)}
    (hn : SP E (fun i ↦ .idx (n i)))
    (ha : SP E (fun i ↦ .vec (e i) fun j ↦ .idx (a i j))) :
    SP E (fun i ↦ .vec (e i) fun j ↦ .idx (Fin.natAdd (n i) (a i j))) := by
  refine ha.len.vec fun _ l hj ↦ ?_
  exact (hn.pull l).add ((ha.pull l).get (i := fun i ↦ i.2) hj)

private theorem disjointPathsForBatch_aux_endpointNumbers (hn : SP E (fun i ↦ .idx (n i))) :
    SP E (fun i ↦ .vec (n i) fun j ↦ .idx j.val) :=
  hn.vec fun _ _ hj ↦ hj

private theorem disjointPathsForBatch_aux_padFractions {c : ∀ i, IP.Fractions (e i)}
    (h : SP E (fun i ↦ .fractions (c i))) (hd : SP E (fun i ↦ .idx (d i))) :
    SP E (fun i ↦ .fractions (pad (c i) (d i))) := by
  have hn : SP E (fun i ↦ .rats fun _ : Fin (d i) ↦ ((1 : ℕ) : ℚ)) :=
    hd.vector fun D _ _ ↦ (oneQ D).congr fun _ ↦ by simp
  refine (GroupConstrainedIP.Certificates.appendProgram h.fst hd.zeroHeights).both (Q := fun _ _ ↦ True) ?_
  exact Run.concat (U := fun _ ↦ ℕ) (encode := fun _ a ↦ .rat a) (x := fun i ↦ (c i).den)
    (y := fun i (_ : Fin (d i)) ↦ 1) h.snd hn

private theorem disjointPathsForBatch_aux_finiteEnds {x : ∀ u, Fin (e u) → ℤ} (hx : SP E (fun u ↦ .heights (x u))) :
    SP E (fun u ↦ .ends (fun i ↦ some (x u i))) :=
  hx.len.vec fun D l hi ↦ (yes D).both ((hx.pull l).entry hi)

private theorem disjointPathsForBatch_aux_flowIncidence {a b : ∀ u, Fin (e u) → Fin (n u)}
    (hn : SP E (fun u ↦ .idx (n u)))
    (ha : SP E (fun u ↦ .vec (e u) fun i ↦ .idx (a u i)))
    (hb : SP E (fun u ↦ .vec (e u) fun i ↦ .idx (b u i))) :
    SP E (fun u ↦ .mat (overQ (incidence (a u) (b u)))) := by
  refine hn.vec fun D l hi ↦ ?_
  refine (ha.len.pull l).vector fun C k hj ↦ ?_
  have hA := (((ha.pull l).pull k).get hj).eqFin (hi.pull k)
  have hB := (((hb.pull l).pull k).get hj).eqFin (hi.pull k)
  refine ((hA.iteQ (oneQ C) (zeroQ C)).subQ (hB.iteQ (oneQ C) (zeroQ C))).congr fun i ↦ ?_
  simp [overQ,incidence,Polyhedra.Digraph.incidence]

private theorem disjointPathsForBatch_aux_oneHeights (h : SP E (fun i ↦ .idx (n i))) :
    SP E (fun i ↦ .heights (1 : Fin (n i) → ℤ)) := by
  refine h.vector fun D _ _ ↦ ?_
  simpa using oneQ D

variable {q : Ω → ℕ} {G : Ω → Type*}

private theorem disjointPathsForBatch_aux_groupAt {i : ∀ u, Fin (q u)} (g : ∀ u, Fin (q u) ≃ G u)
    (hi : SP E (fun u ↦ .idx (i u).val)) :
    SP E (fun u ↦ .element (g u) (g u (i u))) :=
  hi.congr fun u ↦ by simp [Value.element]

end GroupSFM.Machine.Run


/-!
### Unit vertex capacities

Split each vertex into an outgoing copy with supply one and an incoming
copy with demand one. A free idle arc carries the unused capacity between
the copies. The two copies of the hub are the common source and sink,
each with value J. Every other arc touches an ordinary vertex and thus
also carries at most one unit.

Identifying corresponding copies gives a circulation. In its binary
decomposition, cycles through the hub give the paths after removing
the hub. The remaining cycles can be discarded at no increase in cost.
-/

namespace disjointPathsForBatch_aux_Routing.Port

open GainGraphs Graphic Polyhedra Finset

variable {n e : ℕ} {G : Type*} (D : GainMultidigraph (Fin n) (Fin e) G)

abbrev V (n : ℕ) := Fin (n+1)
abbrev N (n e : ℕ) := e + (n+(n+n))
abbrev E (n e : ℕ) := Fin (N n e)

def atV (u : Fin n) : V n := u.castAdd 1
def hub : V n := (0:Fin 1).natAdd n
def edge (a : Fin e) : E n e := a.castAdd _
def enter (u : Fin n) : E n e := (u.castAdd _).natAdd _
def leave (u : Fin n) : E n e := ((u.castAdd _).natAdd _).natAdd _
def idle (u : Fin n) : E n e := ((u.natAdd _).natAdd _).natAdd _

private theorem disjointPathsForBatch_aux_byArc {P : E n e → Prop}
    (a : ∀ j, P (edge j)) (b : ∀ j, P (enter j))
    (c : ∀ j, P (leave j)) (d : ∀ j, P (idle j)) : ∀ j, P j := by
  rw [Fin.forall_fin_add]
  refine ⟨a, ?_⟩
  rw [Fin.forall_fin_add]
  refine ⟨b, ?_⟩
  rw [Fin.forall_fin_add]
  exact ⟨c,d⟩

private theorem disjointPathsForBatch_aux_byVertex {P : V n → Prop}
    (a : ∀ j, P (atV j)) (b : P hub) : ∀ j, P j := by
  rw [Fin.forall_fin_add]
  refine ⟨a, fun j ↦ ?_⟩
  rw [Fin.eq_zero j]
  exact b

def pathGraph : GainMultidigraph (V n) (E n e) Unit where
  tail := Fin.append (atV ∘ D.tail)
    (Fin.append (fun _ ↦ hub) (Fin.append atV atV))
  head := Fin.append (atV ∘ D.head)
    (Fin.append atV (Fin.append (fun _ ↦ hub) atV))
  gain := fun _ ↦ ()

def fee (c : Fin e → ℚ) : E n e → ℚ := Fin.append c 0

def can (S : Finset (Fin n)) (u : Fin n) : ℤ := if u ∈ S then 1 else 0

def cap (S T : Finset (Fin n)) : E n e → ℤ :=
  Fin.append 1 (Fin.append (can S) (Fin.append (can T) 1))

def demand (J : ℕ) : V n → ℤ := Fin.append 1 (fun _ ↦ J)

def job (S T : Finset (Fin n)) (J : ℕ) : Flow ((n+1)+(n+1)) (N n e) where
  tail := fun i ↦ ((pathGraph D).tail i).castAdd (n+1)
  head := fun i ↦ ((pathGraph D).head i).natAdd (n+1)
  lo := 0
  hi := cap S T
  balance := Fin.append (demand J) (-(demand J))

variable {D} {S T : Finset (Fin n)} {J : ℕ}

private theorem disjointPathsForBatch_aux_cap_le (a : E n e) : cap S T a ≤ 1 := by
  revert a
  apply disjointPathsForBatch_aux_byArc <;> intro i <;>
    simp only [cap,edge,enter,leave,idle,can,Fin.append_left,Fin.append_right,Pi.one_apply] <;>
    try split <;> norm_num
  all_goals norm_num

private theorem disjointPathsForBatch_aux_cap_nonneg (a : E n e) : 0 ≤ cap S T a := by
  revert a
  apply disjointPathsForBatch_aux_byArc <;> intro i <;>
    simp only [cap,edge,enter,leave,idle,can,Fin.append_left,Fin.append_right,Pi.one_apply] <;>
    try split <;> norm_num
  all_goals norm_num

/-- Send one unit in and out at an ordinary vertex, J at the port. -/
structure Assignment (D : GainMultidigraph (Fin n) (Fin e) G)
    (S T : Finset (Fin n)) (J : ℕ) (x : E n e → ℚ) : Prop where
  out : send (pathGraph D).tail x = intVec ℚ (demand J)
  into : send (pathGraph D).head x = intVec ℚ (demand J)
  pos : ∀ a, 0 ≤ x a
  fits : ∀ a, x a ≤ cap S T a

private theorem disjointPathsForBatch_aux_assigned {x : E n e → ℚ} :
    (job D S T J).Relaxed x ↔ Assignment D S T J x := by
  rw [Flow.Relaxed,funext_iff,Fin.forall_fin_add]
  simp only [job,boundary_apply,
    disjointPathsForBatch_aux_send_ll,disjointPathsForBatch_aux_send_lr,
      disjointPathsForBatch_aux_send_rl,disjointPathsForBatch_aux_send_rr,
      intVec,Fin.append_left,Fin.append_right,
    Pi.neg_apply,Int.cast_neg,Int.cast_zero,Pi.zero_apply,sub_zero,zero_sub,neg_inj]
  exact ⟨fun h ↦ ⟨funext h.1.1,funext h.1.2,h.2.1,h.2.2⟩,
    fun h ↦ ⟨⟨congrFun h.out,congrFun h.into⟩,h.pos,h.fits⟩⟩

end disjointPathsForBatch_aux_Routing.Port

namespace disjointPathsForBatch_aux_Routing

open GainGraphs Finset Matrix

variable {A : Type*} [DecidableEq A]

def point (a : A) (b : A) : ℚ := if b = a then 1 else 0

def visit (l : List A) (a : A) := (l.map (point a)).sum

private theorem disjointPathsForBatch_aux_point_nonneg (a b : A) : 0 ≤ point a b := by unfold point; split <;> simp

private theorem disjointPathsForBatch_aux_visit_nonneg (l : List A) (a : A) : 0 ≤ visit l a :=
  Toll.sum_nonneg (disjointPathsForBatch_aux_point_nonneg a) l

private theorem disjointPathsForBatch_aux_visit_zero {l : List A} {a : A} (h : a ∉ l) : visit l a = 0 := by
  induction l with
  | nil => rfl
  | cons b l ih =>
    simp only [List.mem_cons,not_or] at h
    rw [visit,List.map_cons,List.sum_cons,point,ite_eq_right (Ne.symm h.1),zero_add]
    exact ih h.2

private theorem disjointPathsForBatch_aux_visit_at {l : List A} (h : l.Nodup) (a : A) :
    visit l a = if a ∈ l then 1 else 0 := by
  rw [visit,← List.sum_toFinset _ h]
  unfold point
  simp

private theorem disjointPathsForBatch_aux_point_weight [Fintype A] (f : A → ℚ) (l : List A) :
    f ⬝ᵥ visit l = (l.map f).sum := by
  induction l with
  | nil => simp [dotProduct,visit]
  | cons b l ih =>
    simp only [dotProduct,visit,List.map_cons,List.sum_cons,mul_add,sum_add_distrib] at ih ⊢
    rw [ih]
    simp [point,mul_ite]

variable {V E G : Type*} [DecidableEq V] {D : GainMultidigraph V E G}

def visits (W : Walk D) (v : V) := visit W.verts v

private theorem disjointPathsForBatch_aux_visits_mem {W : Walk D} (h : W.verts.Nodup) (v : V) :
    visits W v = if v ∈ W.verts then 1 else 0 := disjointPathsForBatch_aux_visit_at h v

private theorem disjointPathsForBatch_aux_visits_pos (W : Walk D) (v : V) : 0 ≤ visits W v :=
  disjointPathsForBatch_aux_visit_nonneg _ _

private theorem disjointPathsForBatch_aux_visits_le {W : Walk D} {v : V} (h : v ∈ W.verts) :
    1 ≤ visits W v := by
  simpa [point,visits,visit] using Toll.entry_le (disjointPathsForBatch_aux_point_nonneg v) h

/-- Cost and load requirements count occurrences even for walks with repetitions. -/
structure Fractional {ι : Type*} [Fintype ι] (S T : Finset V)
    (c : E → ℚ) (J : ℕ) (r : ℚ) (P : ι → Walk D) (w : ι → ℚ) : Prop where
  pos : ∀ i, 0 ≤ w i
  first : ∀ i, (P i).start ∈ S
  last : ∀ i, (P i).finish ∈ T
  volume : ∑ i, w i = J
  cap : ∀ v, ∑ i, w i * visits (P i) v ≤ 1
  cost : ∑ i, w i * ((P i).arcs.map c).sum ≤ r

end disjointPathsForBatch_aux_Routing

namespace disjointPathsForBatch_aux_Routing.Port

open GainGraphs Finset Graphic Matrix

variable {n e : ℕ} {G : Type*} {D : GainMultidigraph (Fin n) (Fin e) G}
    (W : Walk D)

def tour : List (E n e) := enter W.start :: (W.arcs.map edge ++ [leave W.finish])

private theorem disjointPathsForBatch_aux_tour_src : (tour W).map (pathGraph D).tail = hub :: W.verts.map atV := by
  rw [Walk.verts,← follows_vertices W.follows]
  simp only [tour,List.map_cons,List.map_append,List.map_map,List.map_nil]
  simp only [Function.comp_def,pathGraph,edge,enter,leave,Fin.append_left,Fin.append_right]

private theorem disjointPathsForBatch_aux_tour_dst : (tour W).map (pathGraph D).head = W.verts.map atV ++ [hub] := by
  simp only [Walk.verts,tour,List.map_cons,List.map_append,List.map_map,List.map_nil,
    List.cons_append]
  simp only [Function.comp_def,pathGraph,edge,enter,leave,Fin.append_left,Fin.append_right]

private theorem disjointPathsForBatch_aux_tour_cost (c : Fin e → ℚ) :
    ((tour W).map (fee c)).sum = (W.arcs.map c).sum := by
  simp only [tour,List.map_cons,List.map_append,List.map_map,List.map_nil,
    Function.comp_def,fee,edge,enter,leave,Fin.append_left,Fin.append_right,
    List.sum_append,List.sum_cons,List.sum_nil,Pi.zero_apply,zero_add,add_zero]

private theorem disjointPathsForBatch_aux_tour_allowed {S T : Finset (Fin n)}
    (h : W.start ∈ S) (t : W.finish ∈ T) {a : E n e} (ha : a ∈ tour W) :
    cap S T a = 1 := by
  simp only [tour,List.mem_cons,List.mem_append,List.mem_nil_iff,or_false,List.mem_map] at ha
  rcases ha with rfl|⟨i,_,rfl⟩|rfl <;>
    simp only [cap,edge,enter,leave,Fin.append_left,Fin.append_right,can,
      ite_eq_left h,ite_eq_left t,Pi.one_apply]

private theorem disjointPathsForBatch_aux_send_visit (f : E n e → V n) (l : List (E n e)) (v : V n) :
    send f (visit l) v = visit (l.map f) v := by
  simp only [visit,List.map_map]
  rw [← disjointPathsForBatch_aux_point_weight]
  simp [send_apply,dotProduct,point,ite_mul]

private theorem disjointPathsForBatch_aux_hub_ne (v : Fin n) : hub ≠ atV v := disjointPathsForBatch_aux_different' _ _
private theorem disjointPathsForBatch_aux_at_ne (v : Fin n) : atV v ≠ hub := (disjointPathsForBatch_aux_hub_ne v).symm

private theorem disjointPathsForBatch_aux_visit_lift (l : List (Fin n)) (v : Fin n) :
    visit (l.map atV) (atV v) = visit l v := by
  unfold visit point
  simp [Function.comp_def,atV]

private theorem disjointPathsForBatch_aux_visit_hub (l : List (Fin n)) :
    visit (l.map atV) hub = 0 := by
  apply disjointPathsForBatch_aux_visit_zero
  simp [disjointPathsForBatch_aux_at_ne]

/-- Sending from tour tails gives the same occurrence vector as
sending from tour heads. -/
private theorem disjointPathsForBatch_aux_marginals (v : V n) :
    let x := visit (tour W)
    send (pathGraph D).tail x v = send (pathGraph D).head x v := by
  simp only [disjointPathsForBatch_aux_send_visit,disjointPathsForBatch_aux_tour_src,
    disjointPathsForBatch_aux_tour_dst,visit,List.map_cons,List.map_append,List.map_nil,
    List.sum_cons,List.sum_append,List.sum_nil,add_zero]
  exact add_comm _ _

private theorem disjointPathsForBatch_aux_marginals_hub : send (pathGraph D).tail (visit (tour W)) hub = 1 := by
  have h := disjointPathsForBatch_aux_visit_hub W.verts
  rw [disjointPathsForBatch_aux_send_visit,disjointPathsForBatch_aux_tour_src,visit,List.map_cons,List.sum_cons]
  rw [visit] at h
  rw [h,add_zero]
  simp [point]

private theorem disjointPathsForBatch_aux_marginals_vertex (v : Fin n) :
    send (pathGraph D).tail (visit (tour W)) (atV v) = visits W v := by
  rw [disjointPathsForBatch_aux_send_visit,disjointPathsForBatch_aux_tour_src,visit,List.map_cons,List.sum_cons,point,
    ite_eq_right (disjointPathsForBatch_aux_hub_ne _),zero_add]
  exact disjointPathsForBatch_aux_visit_lift _ _

end disjointPathsForBatch_aux_Routing.Port

namespace disjointPathsForBatch_aux_Routing.Port

open GainGraphs Finset Graphic Matrix

variable {n e : ℕ} {G ι : Type*} [Fintype ι]
    {D : GainMultidigraph (Fin n) (Fin e) G}
    (P : ι → Walk D) (w : ι → ℚ)

def spare (v : Fin n) : ℚ := 1 - ∑ i, w i * visits (P i) v

def fill (a : E n e) : ℚ := (∑ i, w i * visit (tour (P i)) a) +
  ∑ v : Fin n, spare P w v * visit [idle v] a

private theorem disjointPathsForBatch_aux_price_fill (f : E n e → ℚ) :
    f ⬝ᵥ fill P w = (∑ i, w i * ((tour (P i)).map f).sum) +
      ∑ v : Fin n, spare P w v * f (idle v) := by
  unfold fill dotProduct
  simp only [mul_add,sum_add_distrib,mul_sum]
  congr 1
  · rw [sum_comm]
    refine sum_congr rfl fun i _ ↦ ?_
    rw [← disjointPathsForBatch_aux_point_weight,dotProduct,mul_sum]
    exact sum_congr rfl fun a _ ↦ mul_left_comm _ _ _
  rw [sum_comm]
  refine sum_congr rfl fun v _ ↦ ?_
  simp [visit,point,mul_ite,mul_comm]

private theorem disjointPathsForBatch_aux_send_fill (f : E n e → V n) (u : V n) :
    send f (fill P w) u =
      (∑ i, w i * send f (visit (tour (P i))) u) +
      ∑ v : Fin n, spare P w v * point u (f (idle v)) := by

  convert disjointPathsForBatch_aux_price_fill P w (point u ∘ f) using 1
  · simp [send_apply,dotProduct,point,ite_mul]
  simp only [disjointPathsForBatch_aux_send_visit,visit,List.map_map,Function.comp_apply]

private theorem disjointPathsForBatch_aux_fill_margins :
    send (pathGraph D).tail (fill P w) = send (pathGraph D).head (fill P w) := by
  funext u
  rw [disjointPathsForBatch_aux_send_fill,disjointPathsForBatch_aux_send_fill]
  congr 1
  · exact sum_congr rfl fun i _ ↦ congrArg (w i * ·) (disjointPathsForBatch_aux_marginals _ _)
  simp only [pathGraph,idle,Fin.append_right]

private theorem disjointPathsForBatch_aux_fill_demand {J : ℕ} (hv : ∑ i, w i = J) :
    send (pathGraph D).tail (fill P w) = Polyhedra.intVec ℚ (demand J) := by
  funext u
  revert u
  apply disjointPathsForBatch_aux_byVertex
  · intro v
    rw [disjointPathsForBatch_aux_send_fill]
    simp only [disjointPathsForBatch_aux_marginals_vertex]
    simp only [Polyhedra.intVec,demand,atV,Fin.append_left,
      pathGraph,idle,Fin.append_right]
    simp [point,mul_ite,spare]
  rw [disjointPathsForBatch_aux_send_fill]
  simp only [disjointPathsForBatch_aux_marginals_hub,mul_one,hv]
  simp only [pathGraph,idle,Fin.append_right,point,ite_eq_right (disjointPathsForBatch_aux_at_ne _),
    mul_zero,sum_const_zero,add_zero]
  simp only [Polyhedra.intVec,demand,hub,Fin.append_right,Int.cast_natCast]

private theorem disjointPathsForBatch_aux_sum_edge_le {x : E n e → ℚ} (hp : ∀ a, 0 ≤ x a)
    (f : E n e → V n) (a : E n e) : x a ≤ send f x (f a) := by
  rw [send_apply]
  simpa only [ite_true] using single_le_sum
    (f := fun i ↦ if f i = f a then x i else 0)
    (fun i _ ↦ by split; exact hp i; exact le_rfl) (mem_univ a)

private theorem disjointPathsForBatch_aux_arc_bound {x : E n e → ℚ} {J : ℕ} (hp : ∀ a, 0 ≤ x a)
    (ho : send (pathGraph D).tail x = Polyhedra.intVec ℚ (demand J))
    (hi : send (pathGraph D).head x = Polyhedra.intVec ℚ (demand J))
    (a : E n e) : x a ≤ 1 := by
  have h : (pathGraph D).tail a ≠ hub ∨ (pathGraph D).head a ≠ hub := by
    revert a
    apply disjointPathsForBatch_aux_byArc <;> intro i <;>
      simp only [pathGraph,edge,enter,leave,idle,Fin.append_left,Fin.append_right,
        Function.comp_apply] <;>
      first | exact Or.inl (disjointPathsForBatch_aux_at_ne _) | exact Or.inr (disjointPathsForBatch_aux_at_ne _)

  have hm (v : V n) (hv : v ≠ hub) : Polyhedra.intVec ℚ (demand J) v = 1 := by
    revert v
    apply disjointPathsForBatch_aux_byVertex
    · intro i _
      simp [Polyhedra.intVec,demand,atV]
    exact fun hn ↦ (hn rfl).elim
  rcases h with h | h
  · exact (disjointPathsForBatch_aux_sum_edge_le hp _ a).trans_eq ((congrFun ho _).trans (hm _ h))
  exact (disjointPathsForBatch_aux_sum_edge_le hp _ a).trans_eq ((congrFun hi _).trans (hm _ h))

private theorem disjointPathsForBatch_aux_idle_allowed (S T : Finset (Fin n)) (v : Fin n) :
    cap S T (idle (e := e) v) = 1 := by
  simp only [cap,idle,Fin.append_right,Pi.one_apply]

variable {P w} {S T : Finset (Fin n)} {J : ℕ} {r : ℚ} {c : Fin e → ℚ}

private theorem disjointPathsForBatch_aux_filled (h : Fractional S T c J r P w) :
    Assignment D S T J (fill P w) := by
  have ho := disjointPathsForBatch_aux_fill_demand P w h.volume
  have hi := (disjointPathsForBatch_aux_fill_margins P w).symm.trans ho
  have hp (a) : 0 ≤ fill P w a :=
    add_nonneg (sum_nonneg fun i _ ↦ mul_nonneg (h.pos i) (disjointPathsForBatch_aux_visit_nonneg _ _))
      (sum_nonneg fun v _ ↦ mul_nonneg (sub_nonneg.mpr (h.cap v)) (disjointPathsForBatch_aux_visit_nonneg _ _))
  refine ⟨ho,hi,hp,fun a ↦ ?_⟩
  by_cases ha : cap S T a = 1
  · rw [ha,Int.cast_one]
    exact disjointPathsForBatch_aux_arc_bound hp ho hi a

  have hz (i) : visit (tour (P i)) a = 0 :=
    disjointPathsForBatch_aux_visit_zero (fun hm ↦ ha (disjointPathsForBatch_aux_tour_allowed _ (h.first i) (h.last i) hm))
  have hz' (v) : visit [idle v] a = 0 :=
    disjointPathsForBatch_aux_visit_zero (fun hm ↦ ha ((List.mem_singleton.mp hm) ▸ disjointPathsForBatch_aux_idle_allowed S T v))
  simp only [fill,hz,hz',mul_zero,sum_const_zero,zero_add]
  exact_mod_cast disjointPathsForBatch_aux_cap_nonneg a

private theorem disjointPathsForBatch_aux_filled_cost (h : Fractional S T c J r P w) :
    fee c ⬝ᵥ fill P w ≤ r := by
  rw [disjointPathsForBatch_aux_price_fill]
  simp only [disjointPathsForBatch_aux_tour_cost]
  simp only [fee,idle,Fin.append_right,Pi.zero_apply,mul_zero,sum_const_zero,add_zero]
  exact h.cost

end disjointPathsForBatch_aux_Routing.Port

namespace disjointPathsForBatch_aux_Routing

open GainGraphs GroupSFM.Machine
open scoped Classical

variable {V E G : Type*} {D : GainMultidigraph V E G}
  {src : E → V} {l : List E} {v : V}

def RootedAt (src : E → V) (l : List E) (v : V) :=
  ∃ i : Fin l.length, src (l.get i) = v

namespace RootedAt

private theorem disjointPathsForBatch_aux_iff : RootedAt src l v ↔ v ∈ l.map src := by
  rw [List.mem_map]
  simp only [RootedAt,List.mem_iff_get]
  exact ⟨fun ⟨i,hi⟩ ↦ ⟨_,⟨i,rfl⟩,hi⟩,fun ⟨_,⟨i,rfl⟩,hi⟩ ↦ ⟨i,hi⟩⟩

variable (h : RootedAt src l v)

noncomputable def slot := pick (P := fun i ↦ src (l.get i) = v) h

noncomputable def turn := l.drop h.slot.val ++ l.take h.slot.val

include h in
private theorem disjointPathsForBatch_aux_perm : h.turn.Perm l := by
  have ht := List.perm_append_comm (l₁ := l.drop h.slot.val) (l₂ := l.take h.slot.val)
  rwa [List.take_append_drop] at ht

variable {s : V} (r : RootedAt D.tail l v)

include r in
private theorem disjointPathsForBatch_aux_follows (hw : Follows D s l s) : Follows D v r.turn v := by
  obtain ⟨t,ha,hb⟩ := (follows_append _ _).mp
    (show Follows D s (l.take r.slot.val ++ l.drop r.slot.val) s by simpa)

  have he : D.tail (l.get r.slot) = t := by
    rw [List.drop_eq_getElem_cons r.slot.isLt] at hb
    exact hb.1
  have hv : D.tail (l.get r.slot) = v := pick_spec r
  rw [← he] at ha hb
  rw [hv] at ha hb
  exact (follows_append ..).mpr ⟨_,hb,ha⟩

end RootedAt

end disjointPathsForBatch_aux_Routing

namespace GroupSFM.Machine.Run

open disjointPathsForBatch_aux_Routing
open scoped Classical

variable {Ω : Type*} {E : Env Ω} {n e : Ω → ℕ}
    {s : ∀ i, Fin (e i) → Fin (n i)}
    {l : ∀ i, List (Fin (e i))} {v : ∀ i, Fin (n i)}
    (hs : SP E (fun i ↦ .indices fun a ↦ (s i a).val))
    (hl : SP E (fun i ↦ .pathIds (l i)))
    (hv : SP E (fun i ↦ .idx (v i).val))

include hs hl hv

private theorem disjointPathsForBatch_aux_hasRoot :
    SP E (fun i ↦ .bit (decide (RootedAt (s i) (l i) (v i)))) :=
  ((hl.pathMap hs).pathMem hv).iff fun _ ↦
    RootedAt.disjointPathsForBatch_aux_iff.symm

private theorem disjointPathsForBatch_aux_rootSlot (h : ∀ i, RootedAt (s i) (l i) (v i)) :
    SP E (fun i ↦ .idx (h i).slot.val) := by
  refine hl.len.selectIndex (R := fun i a ↦ s i ((l i).get a) = v i) h fun _ r ha ↦ ?_
  exact ((hs.pull r).get ((hl.pull r).listGet (i := fun i ↦ i.2) ha)).eqFin (hv.pull r)

private theorem disjointPathsForBatch_aux_turnAt (h : ∀ i, RootedAt (s i) (l i) (v i)) :
    SP E (fun i ↦ .pathIds (h i).turn) :=
  let hj := disjointPathsForBatch_aux_rootSlot hs hl hv h
  (hl.listDrop hj).append (hl.listTake hj)

end GroupSFM.Machine.Run

namespace disjointPathsForBatch_aux_Routing.Port

open GainGraphs

variable {n e : ℕ} {G : Type*} {D : GainMultidigraph (Fin n) (Fin e) G}

private theorem disjointPathsForBatch_aux_atV_inj : Function.Injective (@atV n) := by
  intro i j h
  simpa [atV] using h

private theorem disjointPathsForBatch_aux_classify (a : E n e) :
    (∃ i, a = edge i) ∨ (∃ v, a = enter v) ∨ (∃ v, a = leave v) ∨ (∃ v, a = idle v) := by
  revert a
  refine disjointPathsForBatch_aux_byArc (fun i ↦ .inl ⟨i,rfl⟩) (fun i ↦ .inr (.inl ⟨i,rfl⟩))
    (fun i ↦ .inr (.inr (.inl ⟨i,rfl⟩))) (fun i ↦ .inr (.inr (.inr ⟨i,rfl⟩)))

private theorem disjointPathsForBatch_aux_from_hub {a : E n e} (h : (pathGraph D).tail a = hub) : ∃ u, a = enter u := by
  rcases disjointPathsForBatch_aux_classify a with ⟨_,rfl⟩|⟨u,rfl⟩|⟨_,rfl⟩|⟨_,rfl⟩
  · simp only [pathGraph,edge,Fin.append_left,Function.comp_apply] at h
    exact (disjointPathsForBatch_aux_at_ne _ h).elim
  · exact ⟨u,rfl⟩
  all_goals
    simp only [pathGraph,leave,idle,Fin.append_right,Fin.append_left] at h
    exact (disjointPathsForBatch_aux_at_ne _ h).elim

private theorem disjointPathsForBatch_aux_trace_tail {u : Fin n} {l : List (E n e)}
    (h : Follows (pathGraph D) (atV u) l hub)
    (hu : hub ∉ l.map (pathGraph D).tail) (hn : (l.map (pathGraph D).tail).Nodup) :
    ∃ W : Walk D, W.start = u ∧ l = W.arcs.map edge ++ [leave W.finish] := by
  induction l generalizing u with
  | nil => exact (disjointPathsForBatch_aux_at_ne u h).elim
  | cons a l ih =>
    rw [List.map_cons,List.nodup_cons] at hn
    rw [List.map_cons,List.mem_cons,not_or] at hu
    obtain ⟨hs,hd⟩ := h
    rcases disjointPathsForBatch_aux_classify a with ⟨i,rfl⟩|⟨v,rfl⟩|⟨v,rfl⟩|⟨v,rfl⟩
    · simp only [pathGraph,edge,Fin.append_left,Function.comp_apply] at hs hd
      obtain ⟨W,hw,he⟩ := ih hd hu.2 hn.2
      refine ⟨⟨u,W.finish,i :: W.arcs,disjointPathsForBatch_aux_atV_inj hs,?_⟩,rfl,?_⟩
      · rw [← hw]; exact W.follows
      simp only [he,List.map_cons,List.cons_append]
    · simp only [pathGraph,enter,Fin.append_right,Fin.append_left] at hs
      exact (disjointPathsForBatch_aux_hub_ne _ hs).elim

    · simp only [pathGraph,leave,Fin.append_right,Fin.append_left] at hs hd
      cases l with
      | nil => exact ⟨⟨v,v,[],rfl⟩,disjointPathsForBatch_aux_atV_inj hs,rfl⟩
      | cons j l => exact (hu.2 (List.mem_cons.mpr (.inl hd.1.symm))).elim
    · simp only [pathGraph,idle,Fin.append_right] at hs hd
      cases l with
      | nil => exact (disjointPathsForBatch_aux_at_ne v hd).elim
      | cons j l =>
        apply False.elim
        apply hn.1
        rw [List.map_cons,List.mem_cons]
        left
        simp only [pathGraph,idle,Fin.append_right]
        exact hd.1.symm

private theorem disjointPathsForBatch_aux_trace {l : List (E n e)}
    (h : Follows (pathGraph D) hub l hub) (hu : l ≠ [])
    (hn : (l.map (pathGraph D).tail).Nodup) :
    ∃ W : Walk D, l = tour W ∧ W.verts.Nodup := by
  obtain ⟨a,l,rfl⟩ := List.exists_cons_of_ne_nil hu
  obtain ⟨hs,hd⟩ := h
  rw [List.map_cons,hs,List.nodup_cons] at hn
  obtain ⟨u,rfl⟩ := disjointPathsForBatch_aux_from_hub hs
  simp only [pathGraph,enter,Fin.append_right,Fin.append_left] at hd
  obtain ⟨W,hw,he⟩ := disjointPathsForBatch_aux_trace_tail hd hn.1 hn.2
  have H : enter u :: l = tour W := by rw [tour,hw,he]
  refine ⟨W,H,?_⟩

  have ht : ((tour W).map (pathGraph D).tail).Nodup := by
    rw [← H,List.map_cons,hs,List.nodup_cons]
    exact hn
  rw [disjointPathsForBatch_aux_tour_src,List.nodup_cons] at ht
  exact ht.2.of_map

end disjointPathsForBatch_aux_Routing.Port

namespace disjointPathsForBatch_aux_Routing

open GainGraphs Finset RationalWalks Graphic Polyhedra Matrix

variable {n e : ℕ} {G : Type*}

def Binary (x : Fin e → ℚ) : Prop := ∀ i, x i = 0 ∨ x i = 1

namespace Binary

variable {D : GainMultidigraph (Fin n) (Fin e) G} {x : Fin e → ℚ}

private theorem disjointPathsForBatch_aux_weight (h : Binary x) :
    (cyclePiece D x).weight = 0 ∨ (cyclePiece D x).weight = 1 := by
  rw [cyclePiece]
  split
  · exact h _
  exact .inl rfl

private theorem disjointPathsForBatch_aux_remove (h : Binary x) (hc : Circulation D x) : Binary (next D x) := by
  intro i
  rcases h i with hi|hi
  · exact .inl (le_antisymm ((hc.le _).trans_eq hi) (hc.nonneg _))
  rw [next,hi,Piece.flow]
  rcases h.disjointPathsForBatch_aux_weight (D := D) with hz|hz <;> rw [hz] <;> split <;> simp

private theorem disjointPathsForBatch_aux_iterate (h : Binary x) (hc : Circulation D x) (k : ℕ) :
    Binary ((next D)^[k] x) := by
  induction k with
  | zero => exact h
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact ih.disjointPathsForBatch_aux_remove (hc.iterate k)

private theorem disjointPathsForBatch_aux_unit (h : Binary x) (hc : Circulation D x) (i : Fin e)
    (hi : (decompose D x i).ids ≠ []) : (decompose D x i).weight = 1 := by
  rcases hc.decompose.correct i with he|⟨_,_,hp⟩
  · exact (hi he.1).elim

  exact ((h.disjointPathsForBatch_aux_iterate hc i.val).disjointPathsForBatch_aux_weight (D := D)).resolve_left hp.ne'

end Binary

namespace Port

variable {D : GainMultidigraph (Fin n) (Fin e) G} {x : E n e → ℚ}
  {S T : Finset (Fin n)} {J : ℕ}

private theorem Assignment.disjointPathsForBatch_aux_circ (h : Assignment D S T J x) : Circulation (pathGraph D) x := by
  refine ⟨h.pos,fun v ↦ ?_⟩
  simp only [mul_sub,sum_sub_distrib]
  have he : send (pathGraph D).tail x = send (pathGraph D).head x := h.out.trans h.into.symm
  have he' := congrArg (fun z ↦ v ⬝ᵥ z) he
  simp only [send_dot,mul_comm] at he'
  exact sub_eq_zero.mpr he'.symm

end Port
end disjointPathsForBatch_aux_Routing

namespace disjointPathsForBatch_aux_Routing.Port

open GainGraphs Finset Graphic RationalWalks Matrix Polyhedra
open scoped Classical

variable {n e : ℕ} {G : Type*} (D : GainMultidigraph (Fin n) (Fin e) G)
  (x : E n e → ℚ) {S T : Finset (Fin n)} {J : ℕ}

noncomputable def pieceAt := decompose (pathGraph D) x

noncomputable def selected :=
  univ.filter fun i ↦ RootedAt (pathGraph D).tail (pieceAt D x i).ids hub

variable {D x}

private theorem disjointPathsForBatch_aux_mem_selected (i : E n e) :
    i ∈ selected D x ↔ RootedAt (pathGraph D).tail (pieceAt D x i).ids hub :=
  mem_filter.trans (and_iff_right (mem_univ _))

namespace Assignment

variable (h : Assignment D S T J x) (hb : Binary x)

include h

private theorem disjointPathsForBatch_aux_total (v : V n) :
    ∑ i, (pieceAt D x i).weight * visit ((pieceAt D x i).ids.map (pathGraph D).tail) v =
      intVec ℚ (demand J) v := by
  simp only [pieceAt,visit,List.map_map]
  rw [h.disjointPathsForBatch_aux_circ.decompose.weighted,← h.out]
  simp [send_apply,point,mul_ite]

private theorem disjointPathsForBatch_aux_nodup (i : E n e) :
    ((pieceAt D x i).ids.map (pathGraph D).tail).Nodup := by
  rcases h.disjointPathsForBatch_aux_circ.decompose.correct i with ⟨he,_⟩|⟨C,he,_⟩
  · simp [pieceAt,he]
  rw [pieceAt,← he]
  exact C.nodupVerts

variable {i : E n e}

include hb

private theorem disjointPathsForBatch_aux_weight (hi : i ∈ selected D x) :
    (pieceAt D x i).weight = 1 := by
  refine hb.disjointPathsForBatch_aux_unit h.disjointPathsForBatch_aux_circ i ?_
  have hh := RootedAt.disjointPathsForBatch_aux_iff.mp ((disjointPathsForBatch_aux_mem_selected i).mp hi)
  rintro hs
  simp [pieceAt,hs] at hh

private theorem disjointPathsForBatch_aux_cardinality : (selected D x).card = J := by
  have hv := h.disjointPathsForBatch_aux_total hub
  have he (i) :
      (pieceAt D x i).weight * visit ((pieceAt D x i).ids.map (pathGraph D).tail) hub =
        if i ∈ selected D x then 1 else (0:ℚ) := by
    have hi := (disjointPathsForBatch_aux_mem_selected (D := D) (x := x) i).trans RootedAt.disjointPathsForBatch_aux_iff
    rw [disjointPathsForBatch_aux_visit_at (h.disjointPathsForBatch_aux_nodup i)]
    by_cases hm : i ∈ selected D x
    · rw [ite_eq_left (hi.mp hm),ite_eq_left hm,h.disjointPathsForBatch_aux_weight hb hm,one_mul]
    rw [ite_eq_right (mt hi.mpr hm),ite_eq_right hm,mul_zero]
  simp only [he] at hv
  simp [intVec,demand,hub] at hv
  exact_mod_cast hv

private theorem disjointPathsForBatch_aux_usable (hi : i ∈ selected D x) {a : E n e}
    (ha : a ∈ (pieceAt D x i).ids) : cap S T a = 1 := by
  have hp (j) : 0 ≤ (pieceAt D x j).flow a := by
    rw [Piece.flow]
    split
    · exact (h.disjointPathsForBatch_aux_circ.decompose.correct j).pos
    exact le_rfl
  have he : (∑ j, (pieceAt D x j).flow a) = x a := h.disjointPathsForBatch_aux_circ.decompose.flow _
  have hm := single_le_sum (fun j _ ↦ hp j) (mem_univ i)
  rw [he,Piece.flow,ite_eq_left ha,h.disjointPathsForBatch_aux_weight hb hi] at hm
  exact le_antisymm (disjointPathsForBatch_aux_cap_le a) (by exact_mod_cast hm.trans (h.fits a))

private theorem disjointPathsForBatch_aux_row (hi : i ∈ selected D x) :
    ∃ W : Walk D, ((disjointPathsForBatch_aux_mem_selected i).mp hi).turn = tour W ∧ W.verts.Nodup ∧
      W.start ∈ S ∧ W.finish ∈ T := by
  let r := (disjointPathsForBatch_aux_mem_selected i).mp hi
  have hw := h.disjointPathsForBatch_aux_weight hb hi
  rcases h.disjointPathsForBatch_aux_circ.decompose.correct i with ⟨_,hz⟩|⟨C,he,_⟩
  · exact (zero_ne_one (hz.symm.trans hw)).elim
  have hf : Follows (pathGraph D) C.start (pieceAt D x i).ids C.start := by
    rw [pieceAt,← he]
    exact C.closed ▸ C.follows
  have ht : r.turn ≠ [] :=
    fun hn ↦ C.nonempty (he.trans (List.length_eq_zero_iff.mp
      (r.disjointPathsForBatch_aux_perm.symm.length_eq.trans (congrArg List.length hn))))
  obtain ⟨W,hW,hn⟩ := disjointPathsForBatch_aux_trace
    (r.disjointPathsForBatch_aux_follows hf) ht
    ((r.disjointPathsForBatch_aux_perm.map _).nodup_iff.mpr (h.disjointPathsForBatch_aux_nodup _))

  have hcap (a : E n e) (ha : a ∈ tour W) : cap S T a = 1 :=
    h.disjointPathsForBatch_aux_usable hb hi (r.disjointPathsForBatch_aux_perm.mem_iff.mp (by rw [hW]; exact ha))
  refine ⟨W,hW,hn,?_,?_⟩
  · have hu := hcap (enter W.start) List.mem_cons_self
    simp [cap,can,enter] at hu
    exact hu
  have hv := hcap (leave W.finish) (by simp [tour])
  simp only [cap,can,leave,Fin.append_left,Fin.append_right] at hv
  by_contra hno
  simp [hno] at hv

end Assignment
end disjointPathsForBatch_aux_Routing.Port

namespace disjointPathsForBatch_aux_Routing

open GainGraphs Finset RationalWalks Graphic Matrix Polyhedra

variable {n e : ℕ} {G : Type*} {D : GainMultidigraph (Fin n) (Fin e) G}
  {S T : Finset (Fin n)} {J : ℕ}

structure Paths (S T : Finset (Fin n)) (P : Fin J → Walk D) : Prop where
  first : ∀ i, (P i).start ∈ S
  last : ∀ i, (P i).finish ∈ T
  simple : ∀ i, (P i).verts.Nodup
  separate : Pairwise (fun i j ↦ (P i).verts.Disjoint (P j).verts)

def cost {ι : Type*} [Fintype ι] (P : ι → Walk D) (c : Fin e → ℚ) :=
  ∑ i, ((P i).arcs.map c).sum

private theorem disjointPathsForBatch_aux_inj_bound {ι α : Type*} [Fintype ι] [Fintype α] {f : ι → α}
    (h : Function.Injective f) (p : α → ℚ) (hp : ∀ a, 0 ≤ p a) :
    ∑ i, p (f i) ≤ ∑ a, p a := by
  classical
  rw [← sum_image h.injOn]
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun a _ _ ↦ hp a

private theorem disjointPathsForBatch_aux_disjoint_of_load {P : Fin J → Walk D}
    (h : ∀ v, ∑ i, visits (P i) v ≤ 1) :
    Pairwise (fun i j ↦ (P i).verts.Disjoint (P j).verts) := by
  intro i j hij v hi hj
  have he := (sum_le_sum_of_subset_of_nonneg (f := fun i ↦ visits (P i) v)
    (subset_univ {i,j}) (fun _ _ _ ↦ disjointPathsForBatch_aux_visits_pos _ _)).trans (h v)
  rw [sum_pair hij] at he
  linarith only [he,disjointPathsForBatch_aux_visits_le hi,disjointPathsForBatch_aux_visits_le hj]

namespace Port.Assignment

variable {x : E n e → ℚ} (h : Assignment D S T J x) (hb : Binary x)

noncomputable def slot (i : Fin J) :=
  Graphic.nth (selected D x)
  (Fin.cast (h.disjointPathsForBatch_aux_cardinality hb).symm i)

include h hb

private theorem disjointPathsForBatch_aux_slot_mem (i : Fin J) : h.slot hb i ∈ selected D x :=
  Graphic.nth_mem _ _

private theorem disjointPathsForBatch_aux_root (i : Fin J) :
    RootedAt (pathGraph D).tail (pieceAt D x (h.slot hb i)).ids hub :=
  (disjointPathsForBatch_aux_mem_selected _).mp (h.disjointPathsForBatch_aux_slot_mem hb i)

private theorem disjointPathsForBatch_aux_price_bound {P : Fin J → Walk D}
    (he : ∀ i, (h.disjointPathsForBatch_aux_root hb i).turn = tour (P i))
    (f : E n e → ℚ) (hf : ∀ a, 0 ≤ f a) :
    ∑ i, ((tour (P i)).map f).sum ≤ f ⬝ᵥ x := by
  let p := fun a ↦ (pieceAt D x a).weight * ((pieceAt D x a).ids.map f).sum
  have hp (a) : 0 ≤ p a :=
    mul_nonneg
      (h.disjointPathsForBatch_aux_circ.decompose.correct a).pos
      (Toll.sum_nonneg hf _)

  have hi : Function.Injective (h.slot hb) := by
    intro i j he
    exact Fin.ext (congrArg (@Fin.val (selected D x).card) ((Graphic.nth _).injective he))
  calc
    _ = ∑ i, p (h.slot hb i) := by
      refine sum_congr rfl fun i _ ↦ ?_
      dsimp only [p]
      rw [← he i,h.disjointPathsForBatch_aux_weight hb (h.disjointPathsForBatch_aux_slot_mem hb i),one_mul]
      exact ((h.disjointPathsForBatch_aux_root hb i).disjointPathsForBatch_aux_perm.map _).sum_eq
    _ ≤ ∑ a, p a := disjointPathsForBatch_aux_inj_bound hi p hp
    _ = f ⬝ᵥ x := by
      rw [dotProduct_comm]
      exact h.disjointPathsForBatch_aux_circ.decompose.weighted f

private theorem disjointPathsForBatch_aux_paths {c : Fin e → ℚ} (hc : ∀ a, 0 ≤ c a) :
    ∃ P : Fin J → Walk D, (∀ i, (h.disjointPathsForBatch_aux_root hb i).turn = tour (P i)) ∧
      Paths S T P ∧ cost P c ≤ fee c ⬝ᵥ x := by
  choose P he hn hs ht using fun i ↦ h.disjointPathsForBatch_aux_row hb (h.disjointPathsForBatch_aux_slot_mem hb i)
  refine ⟨P,he,⟨hs,ht,hn,disjointPathsForBatch_aux_disjoint_of_load fun v ↦ ?_⟩,?_⟩
  · let f := fun a ↦ point (atV v) ((pathGraph D).tail a)
    have hl := h.disjointPathsForBatch_aux_price_bound hb he f (fun _ ↦ disjointPathsForBatch_aux_point_nonneg _ _)
    have hv (i) : ((tour (P i)).map f).sum = visits (P i) v := by
      rw [← disjointPathsForBatch_aux_marginals_vertex,disjointPathsForBatch_aux_send_visit,visit,List.map_map]
      rfl

    have hx : f ⬝ᵥ x = send (pathGraph D).tail x (atV v) := by
      simp [dotProduct,send_apply,f,point,ite_mul]
    simp only [hv,hx,h.out] at hl
    simpa [intVec,demand,atV] using hl
  have hp (a : E n e) : 0 ≤ fee c a := by
    induction a using Fin.addCases
    · simpa [fee] using hc _
    simp [fee]
  simpa only [cost,disjointPathsForBatch_aux_tour_cost] using h.disjointPathsForBatch_aux_price_bound hb he (fee c) hp

end Port.Assignment
end disjointPathsForBatch_aux_Routing

namespace GroupSFM.Machine.Run

open GainGraphs disjointPathsForBatch_aux_Routing.Port
open scoped Classical

universe w

variable {Ω : Type w} {B : Env Ω} {n e : Ω → ℕ}
    {G : Ω → Type*} {D : ∀ i, GainMultidigraph (Fin (n i)) (Fin (e i)) (G i)}
    {c : ∀ i, Fin (e i) → ℚ}
    {S T : ∀ i, Finset (Fin (n i))}
    (hn : SP B (fun i ↦ .idx (n i)))
    (hs : SP B (fun i ↦ .indices fun a ↦ ((D i).tail a).val))
    (ht : SP B (fun i ↦ .indices fun a ↦ ((D i).head a).val))
    (hc : SP B (fun i ↦ .rats (c i)))

    (ha : SP B (fun i ↦ .mask (S i))) (hb : SP B (fun i ↦ .mask (T i)))

include hn in
private theorem disjointPathsForBatch_aux_portCopies : SP B (fun i ↦ .indices fun v : Fin (n i) ↦ (atV v).val) :=
  hn.disjointPathsForBatch_aux_endpointNumbers

include hn in
private theorem disjointPathsForBatch_aux_hubs : SP B (fun i ↦ .indices fun _ : Fin (n i) ↦ (hub (n := n i)).val) :=
  hn.vec fun _ l _ ↦ hn.pull l

include hn hs in
private theorem disjointPathsForBatch_aux_portTails :
    SP B (fun i ↦ .indices fun j ↦ ((pathGraph (D i)).tail j).val) := by
  have he : SP B (fun i ↦ .indices fun j ↦ (atV ((D i).tail j)).val) := hs
  exact he.disjointPathsForBatch_aux_appendEndpoints
    (hn.disjointPathsForBatch_aux_hubs.disjointPathsForBatch_aux_appendEndpoints
      (hn.disjointPathsForBatch_aux_portCopies.disjointPathsForBatch_aux_appendEndpoints
        hn.disjointPathsForBatch_aux_portCopies))

include hn ht in
private theorem disjointPathsForBatch_aux_portHeads :
    SP B (fun i ↦ .indices fun j ↦ ((pathGraph (D i)).head j).val) := by
  have he : SP B (fun i ↦ .indices fun j ↦ (atV ((D i).head j)).val) := ht
  exact he.disjointPathsForBatch_aux_appendEndpoints
    (hn.disjointPathsForBatch_aux_portCopies.disjointPathsForBatch_aux_appendEndpoints
      (hn.disjointPathsForBatch_aux_hubs.disjointPathsForBatch_aux_appendEndpoints
        hn.disjointPathsForBatch_aux_portCopies))

include ha in
private theorem disjointPathsForBatch_aux_allowedHeights : SP B (fun i ↦ .heights (can (S i))) := by
  refine ha.len.vector fun F l hj ↦ ?_
  exact (((ha.pull l).mem hj).iteQ (oneQ F) (zeroQ F)).congr fun i ↦ by simp [can]

include hn in
private theorem disjointPathsForBatch_aux_portDemand {J : Ω → ℕ} (hj : SP B (fun i ↦ .idx (J i))) :
    SP B (fun i ↦ .heights (demand (n := n i) (J i))) := by
  refine GroupConstrainedIP.Certificates.appendProgram hn.disjointPathsForBatch_aux_oneHeights ((one B).vector fun F l _ ↦ ?_)
  simpa using (hj.pull l).castQ

end GroupSFM.Machine.Run

namespace GroupSFM.Machine

open disjointPathsForBatch_aux_Routing.Port GainGraphs

namespace Value

variable {n e J : ℕ} {G : Type*} {D : GainMultidigraph (Fin n) (Fin e) G}

private def disjointPathsForBatch_aux_route (W : Walk D) : Value :=
  .pair (.idx W.start.val) (.pair (.idx W.finish.val) (.pathIds W.arcs))

private def disjointPathsForBatch_aux_routes (P : Fin J → Walk D) : Value := .vec J fun j ↦ .disjointPathsForBatch_aux_route (P j)

end Value

namespace Run

variable {Ω : Type*} {B : Env Ω} {n e : Ω → ℕ}
  {G : Ω → Type*} {D : ∀ i, GainMultidigraph (Fin (n i)) (Fin (e i)) (G i)}

private theorem disjointPathsForBatch_aux_readTour {W : ∀ i, Walk (D i)}
    (hn : SP B (fun i ↦ .idx (n i))) (he : SP B (fun i ↦ .idx (e i)))
    (h : SP B (fun i ↦ .pathIds (tour (W i)))) :
    SP B (fun i ↦ .disjointPathsForBatch_aux_route (W i)) := by
  have hu : SP B (fun i ↦ .idx (W i).start) :=
    ((h.listGet (i := fun i ↦ ⟨0,by simp [tour]⟩) (zero B)).sub he).congr fun i ↦ by
      simp [tour,enter]
  have ht := h.listDrop (one B)
  have hl : SP B (fun i ↦ .idx (W i).arcs.length) :=
    (ht.len.sub (one B)).congr fun i ↦ by simp [tour]

  have hx : SP B (fun i ↦ .pathIds ([(leave (e := e i) (W i).finish)])) :=
    (ht.listDrop hl).congr fun i ↦ by
      rw [tour,List.drop_one,List.tail_cons,← List.length_map (f := edge (n := n i)),
        List.drop_left]
      rfl
  have hv : SP B (fun i ↦ .idx (W i).finish) :=
    (((hx.listGet (i := fun _ ↦ ⟨0,by simp⟩) (zero B)).sub he).sub hn).congr fun i ↦ by
      simp [leave]
  refine hu.both (hv.both ((ht.listTake hl).congr fun i ↦ ?_))
  rw [tour,List.drop_one,List.tail_cons,← List.length_map (f := edge (n := n i)),
    List.take_left,Value.pathIds,Value.list_map]
  rfl

open scoped Classical

private theorem disjointPathsForBatch_aux_hubRows {x : ∀ i, E (n i) (e i) → ℚ}
    (hn : SP B (fun i ↦ .idx (n i)))
    (hs : SP B (fun i ↦ .indices fun a ↦ ((pathGraph (D i)).tail a).val))
    (h : SP B (fun i ↦ .vec (N (n i) (e i)) fun j ↦ .cyclePiece (pieceAt (D i) (x i) j))) :
    SP B (fun i ↦ .mask (selected (D i) (x i))) := by
  refine h.len.mask fun F r hj ↦ ?_
  have hv : SP F (fun i ↦ .idx (hub (n := n i.1)).val) := hn.pull r
  exact (disjointPathsForBatch_aux_hasRoot (hs.pull r) ((h.pull r).get hj).fst hv).iff fun _ ↦
    (disjointPathsForBatch_aux_mem_selected _).symm

end Run
end GroupSFM.Machine

namespace GroupSFM.Machine.Run

open GainGraphs disjointPathsForBatch_aux_Routing disjointPathsForBatch_aux_Routing.Port
open scoped Classical

universe w

variable {Ω : Type w} {B : Env Ω} {n e : Ω → ℕ} {J : Ω → ℕ}
    {G : Ω → Type*} {D : ∀ i, GainMultidigraph (Fin (n i)) (Fin (e i)) (G i)}
    {c : ∀ i, Fin (e i) → ℚ}
    {S T : ∀ i, Finset (Fin (n i))}
    (hn : SP B (fun i ↦ .idx (n i)))
    (hs : SP B (fun i ↦ .indices fun a ↦ ((D i).tail a).val))
    (ht : SP B (fun i ↦ .indices fun a ↦ ((D i).head a).val))

include hn hs ht in
private theorem disjointPathsForBatch_aux_decomposePort (hj : SP B (fun i ↦ .idx (J i))) {x : ∀ i, E (n i) (e i) → ℚ}
    (hx : SP B (fun i ↦ .rats (x i)))
    (h : ∀ i, Port.Assignment (D i) (S i) (T i) (J i) (x i))
    (hb : ∀ i, Binary (x i))
    {P : ∀ i, Fin (J i) → Walk (D i)}
    (he : ∀ i j, ((h i).disjointPathsForBatch_aux_root (hb i) j).turn = tour (P i j)) :
    SP B (fun i ↦ .disjointPathsForBatch_aux_routes (P i)) := by

  have hp := hn.disjointPathsForBatch_aux_portTails hs
  have hw := decomposeUnit hp (hn.disjointPathsForBatch_aux_portHeads ht) hx
    (fun i ↦ (h i).disjointPathsForBatch_aux_circ) fun i a ↦
    ((h i).fits a).trans (by exact_mod_cast (disjointPathsForBatch_aux_cap_le (S := S i) (T := T i) a))
  have hm := disjointPathsForBatch_aux_hubRows hn hp hw
  refine hj.vec fun F l hj ↦ ?_
  have hi := (hm.pull l).nthMask (i := fun i : Steps J ↦
    Fin.cast ((h i.1).disjointPathsForBatch_aux_cardinality (hb i.1)).symm i.2) (hj.congr fun _ ↦ rfl)
  have hz := ((hw.pull l).get hi).fst
  have hv : SP F (fun i ↦ .idx (hub (n := n i.1)).val) := hn.pull l
  have hr := disjointPathsForBatch_aux_turnAt (hp.pull l) hz hv fun i ↦ (h i.1).disjointPathsForBatch_aux_root (hb i.1) i.2
  refine disjointPathsForBatch_aux_readTour (hn.pull l) (hs.len.pull l) (hr.congr fun i ↦ ?_)
  exact congrArg Value.pathIds (he i.1 i.2)

end GroupSFM.Machine.Run

/-! ### Splicing at a common lifted vertex and bounding visits -/

namespace disjointPathsForBatch_aux_Batches

open GainGraphs disjointPathsForBatch_aux_Routing

variable {V E G : Type*} [DecidableEq V] {D : GainMultidigraph V E G}

omit [DecidableEq V] in
private theorem disjointPathsForBatch_aux_split (P : Walk D) {v : V} (hv : v ∈ P.verts) :
    ∃ a b, P.arcs = a ++ b ∧ Follows D P.start a v ∧ Follows D v b P.finish := by
  rcases List.mem_cons.mp hv with hs|hv
  · subst v
    exact ⟨[],_,rfl,rfl,P.follows⟩
  obtain ⟨e,he,rfl⟩ := List.mem_map.mp hv
  obtain ⟨a,b,he⟩ := List.append_of_mem he
  have h : P.arcs = (a ++ [e]) ++ b := by simpa using he
  obtain ⟨t,hl,hr⟩ := (follows_append _ _).mp
    (show Follows D P.start ((a ++ [e]) ++ b) P.finish from h ▸ P.follows)
  obtain ⟨_,_,hd⟩ := (follows_append a [e]).mp hl
  obtain rfl : D.head e = t := hd.2
  exact ⟨_,_,h,hl,hr⟩

private theorem disjointPathsForBatch_aux_splice {c : E → ℚ} (hc : ∀ a, 0 ≤ c a) (P Q : Walk D)
    (hm : ¬ P.verts.Disjoint Q.verts) :
    ∃ W : Walk D, W.start = P.start ∧ W.finish = Q.finish ∧
      (W.arcs.map c).sum ≤ (P.arcs.map c).sum + (Q.arcs.map c).sum ∧
      ∀ u, visits W u ≤ visits P u + visits Q u := by
  obtain ⟨v,hv,hv'⟩ : ∃ v ∈ P.verts, v ∈ Q.verts := by
    by_contra! hn
    exact hm fun _ ↦ hn _
  obtain ⟨a,b,hP,ha,_⟩ := disjointPathsForBatch_aux_split P hv
  obtain ⟨s,t,hQ,_,ht⟩ := disjointPathsForBatch_aux_split Q hv'
  let W : Walk D := ⟨P.start,Q.finish,a ++ t,(follows_append ..).mpr ⟨v,ha,ht⟩⟩
  refine ⟨W,rfl,rfl,?_,fun u ↦ ?_⟩
  · simp only [W,hP,hQ,List.map_append,List.sum_append]
    linarith only [Toll.sum_nonneg hc b,Toll.sum_nonneg hc s]
  simp only [visits,visit,Walk.verts,W,hP,hQ,List.map_append,List.map_cons,List.sum_append,List.sum_cons]
  linarith only [disjointPathsForBatch_aux_point_nonneg u Q.start,
    Toll.sum_nonneg (disjointPathsForBatch_aux_point_nonneg u) (b.map D.head),
    Toll.sum_nonneg (disjointPathsForBatch_aux_point_nonneg u) (s.map D.head)]

end disjointPathsForBatch_aux_Batches

namespace GroupSFM.Machine.Run

open RationalWalks GainGraphs
open scoped Classical

variable {Ω : Type*} {E : Env Ω} {e n q : Ω → ℕ}
    {G : Ω → Type*} [∀ i, AddCommGroup (G i)]
    {D : ∀ i, GainMultidigraph (Fin (n i)) (Fin (e i)) (G i)}
    {g : ∀ i, Fin (q i) ≃ G i}
      {l : ∀ i, List (Fin (e i))}
    (ht : SP E (fun i ↦ .group (g i)))

    (hs : SP E (fun i ↦ .indices (fun j ↦ ((D i).tail j).val)))
    (hg : SP E (fun i ↦ .labels (g i) (D i).gain))
    (hl : SP E (fun i ↦ .pathIds (l i)))

include ht hl in
theorem pathGain {f : ∀ i, Fin (e i) → G i} (hf : SP E (fun i ↦ .labels (g i) (f i))) :
    SP E (fun i ↦ .element (g i) ((l i).map (f i)).sum) := by
  let v := fun i (j : Fin (l i).length) ↦ f i ((l i).get j)
  have hv : SP E (fun i ↦ .labels (g i) (v i)) :=
    hl.len.vec fun _ r hj ↦ (hf.pull r).get ((hl.pull r).listGet (i := fun i ↦ i.2) hj)
  refine (hv.sumArray (G := G) (x := v) (enc := fun i ↦ Value.element (g i))
    ht.fst ⟨?_, .const 0⟩ (fun _ r a b ↦ (ht.pull r).plus a b)).congr ?_
  · exact (ht.snd.len.idx_time.pull Sigma.fst).mono fun i ↦
      ((g i.1).symm (upto (v i.1) i.2.val)).isLt
  · intro i
    rw [← List.sum_ofFn,show v i = f i ∘ (l i).get from rfl,← List.map_ofFn,List.ofFn_get]

end GroupSFM.Machine.Run

/-! ### Lifting a cycle from its assigned vertex using rectangular indices -/

namespace disjointPathsForBatch_aux_CycleLift

open GainGraphs Graphic.Grid

abbrev Node (n q : ℕ) := Fin (n*q)

def atNode {G : Type*} {n q : ℕ} (g : Fin q ≃ G) (v : Fin n) (a : G) := pack v (g.symm a)

abbrev Edge (e q : ℕ) := Fin (e*q)

variable {n e q : ℕ} {G : Type*} [AddCommGroup G]
  (g : Fin q ≃ G) (D : GainMultidigraph (Fin n) (Fin e) G)

def graph : GainMultidigraph (Node n q) (Edge e q) Unit where
  tail := flat fun a i ↦ pack (D.tail a) i
  head := flat fun a i ↦ atNode g (D.head a) (g i + D.gain a)
  gain := fun _ ↦ ()

def price (d : Fin e → ℚ) : Edge e q → ℚ := flat fun a _ ↦ d a

variable {g D} {l : List (Edge e q)} {u v : Node n q}

private theorem disjointPathsForBatch_aux_projected (h : Follows (graph g D) u l v) :
    Follows D (row u) (l.map row) (row v) := by
  induction l generalizing u with
  | nil => obtain rfl : u = v := h; rfl
  | cons a l ih =>
    obtain ⟨rfl,h⟩ := h
    simpa [graph,atNode,flat,Follows] using ih h

def project (W : Walk (graph g D)) : Walk D :=
  ⟨_,_,_,disjointPathsForBatch_aux_projected W.follows⟩

private theorem disjointPathsForBatch_aux_project_price (W : Walk (graph g D)) (d : Fin e → ℚ) :
    ((project W).arcs.map d).sum = (W.arcs.map (price d)).sum := by
  rw [project,List.map_map]
  rfl

end disjointPathsForBatch_aux_CycleLift

namespace disjointPathsForBatch_aux_CycleLift

open GainGraphs Graphic.Grid

variable {n e q : ℕ} {G : Type*} [AddCommGroup G]
  (g : Fin q ≃ G) (D : GainMultidigraph (Fin n) (Fin e) G)

def indexed : List (Fin e) → G → List (Edge e q)
  | [], _ => []
  | a :: l, t => pack a (g.symm t) :: indexed l (t + D.gain a)

variable (l : List (Fin e)) (t : G)

private theorem disjointPathsForBatch_aux_forget : (indexed g D l t).map row = l := by
  induction l generalizing t <;> simp_all [indexed]

private theorem disjointPathsForBatch_aux_indexed_steps (i : Fin l.length) :
    (indexed g D l t)[i.val]? =
      some (pack (l.get i) (g.symm (t + ((l.take i.val).map D.gain).sum))) := by
  induction l generalizing t with
  | nil => exact Fin.elim0 i
  | cons a l ih =>
    cases i using Fin.cases with
    | zero => simp [indexed]
    | succ j => simpa [indexed,add_assoc] using ih (t + D.gain a) j

private theorem disjointPathsForBatch_aux_indexed_array :
    indexed g D l t = List.ofFn fun i : Fin l.length ↦
      pack (l.get i) (g.symm (t + ((l.take i.val).map D.gain).sum)) := by
  have hlen : (indexed g D l t).length = l.length := by
    simpa using congrArg List.length (disjointPathsForBatch_aux_forget g D l t)
  apply List.ext_getElem
  · simpa
  intro i hi _
  rw [List.getElem_ofFn]
  exact Option.some.inj ((List.getElem?_eq_getElem hi).symm.trans
    (disjointPathsForBatch_aux_indexed_steps g D l t ⟨i,hlen ▸ hi⟩))

variable {l D}

private theorem disjointPathsForBatch_aux_indexed_follows {u v : Fin n} (h : Follows D u l v) :
    Follows (graph g D) (atNode g u t) (indexed g D l t)
      (atNode g v (t + (l.map D.gain).sum)) := by
  induction l generalizing u t with
  | nil => obtain rfl : u = v := h; simp [indexed,Follows]
  | cons a l ih =>
    obtain ⟨rfl,h⟩ := h
    simpa [Follows,indexed,graph,atNode,add_assoc] using ih (t + D.gain a) h

end disjointPathsForBatch_aux_CycleLift

namespace disjointPathsForBatch_aux_CycleLift

open GainGraphs Graphic.Grid disjointPathsForBatch_aux_Routing

variable {n e q : ℕ} {G : Type*} [AddCommGroup G]
  {D : GainMultidigraph (Fin n) (Fin e) G}
  (g : Fin q ≃ G) (C : SimpleCycle D) {v : Fin n}
  (h : RootedAt D.tail C.arcs v) (t : G)

noncomputable def rebase : Walk (graph g D) where
  start := atNode g v t
  finish := atNode g v (t + C.gain)
  arcs := indexed g D h.turn t
  follows := by
    have hw := h.disjointPathsForBatch_aux_follows (show Follows D C.start C.arcs C.start by
      simpa only [C.closed] using C.follows)
    simpa only [(h.disjointPathsForBatch_aux_perm.map D.gain).sum_eq,SimpleCycle.gain,Walk.gain] using
      disjointPathsForBatch_aux_indexed_follows g t hw

private theorem disjointPathsForBatch_aux_rebase_first : row (rebase g C h t).start = v := by
  simp [rebase,atNode]

private theorem disjointPathsForBatch_aux_rebase_last : row (rebase g C h t).finish = v := by
  simp [rebase,atNode]

private theorem disjointPathsForBatch_aux_rebase_price (d : Fin e → ℚ) :
    ((rebase g C h t).arcs.map (price d)).sum = (C.arcs.map d).sum := by
  rw [← disjointPathsForBatch_aux_project_price]
  exact (congrArg (fun l : List (Fin e) ↦ (l.map d).sum) (disjointPathsForBatch_aux_forget g D h.turn t)).trans
    (h.disjointPathsForBatch_aux_perm.map d).sum_eq

private theorem disjointPathsForBatch_aux_tails :
    (((rebase g C h t).arcs.map (graph g D).tail).map row).Perm (C.arcs.map D.tail) := by
  refine List.Perm.trans ?_ (h.disjointPathsForBatch_aux_perm.map D.tail)
  rw [← disjointPathsForBatch_aux_forget g D h.turn t]
  simp [graph,flat,Function.comp_def,rebase]

private theorem disjointPathsForBatch_aux_rebase_projects {x : Node n q} (hx : x ∈ (rebase g C h t).verts) :
    row x ∈ C.verts := by
  rw [walk_verts_eq,List.mem_append] at hx
  simp only [SimpleCycle.verts,List.mem_toFinset]
  rcases hx with hx|hx
  · exact (disjointPathsForBatch_aux_tails g C h t).mem_iff.mp (List.mem_map_of_mem hx)
  rw [List.mem_singleton] at hx
  rw [hx,disjointPathsForBatch_aux_rebase_last]
  exact RootedAt.disjointPathsForBatch_aux_iff.mp h

private theorem disjointPathsForBatch_aux_rebase_simple (hne : C.gain ≠ 0) : (rebase g C h t).verts.Nodup := by
  have hn := (disjointPathsForBatch_aux_tails g C h t).nodup_iff.mpr C.nodupVerts
  have huv : (rebase g C h t).start ≠ (rebase g C h t).finish := by
    intro he
    have hc := congrArg (fun x ↦ g (col x)) he
    simp only [rebase,atNode,col_pack,Equiv.apply_symm_apply] at hc
    exact hne (add_left_cancel (hc.symm.trans (add_zero t).symm))
  have hs := start_mem_verts (rebase g C h t)
  rw [walk_verts_eq,List.mem_append,List.mem_singleton] at hs
  rw [walk_verts_eq,List.nodup_append_comm,List.singleton_append,List.nodup_cons]
  refine ⟨fun hf ↦ huv (List.inj_on_of_nodup_map hn (hs.resolve_right huv) hf ?_),
    .of_map row hn⟩
  rw [disjointPathsForBatch_aux_rebase_first,disjointPathsForBatch_aux_rebase_last]

end disjointPathsForBatch_aux_CycleLift

namespace GroupSFM.Machine.Run

open disjointPathsForBatch_aux_CycleLift GainGraphs Graphic.Grid disjointPathsForBatch_aux_Routing
open scoped Classical

variable {Ω : Type*} {E : Env Ω} {n e q : Ω → ℕ}
    {G : Ω → Type*} [∀ i, AddCommGroup (G i)]
    {g : ∀ i, Fin (q i) ≃ G i}
    {D : ∀ i, GainMultidigraph (Fin (n i)) (Fin (e i)) (G i)}
    (ht : SP E (fun i ↦ .group (g i)))
    (hs : SP E (fun i ↦ .indices fun a ↦ ((D i).tail a).val))
    (hd : SP E (fun i ↦ .indices fun a ↦ ((D i).head a).val))
    (hg : SP E (fun i ↦ .labels (g i) (D i).gain))

include ht hs in
private theorem disjointPathsForBatch_aux_cycleSrc :
    SP E (fun i ↦ .indices (fun a ↦ ((graph (g i) (D i)).tail a).val)) := by
  have hq := ht.snd.len
  refine Run.gridBlock (x := fun i a j ↦ .idx (pack ((D i).tail a) j).val) ?_ hq
  refine hs.len.vec fun _ r ha ↦ ?_
  exact (hq.pull r).vec fun _ l hj ↦
    (hq.pull (l.trans r)).packIndex (((hs.pull r).get ha).pull l) hj

include ht hd hg in
private theorem disjointPathsForBatch_aux_cycleDst :
    SP E (fun i ↦ .indices (fun a ↦ ((graph (g i) (D i)).head a).val)) := by
  have hq := ht.snd.len
  refine Run.gridBlock (x := fun i a j ↦
    .idx (atNode (g i) ((D i).head a) (g i j + (D i).gain a)).val) ?_ hq
  refine hd.len.vec fun _ r ha ↦ ?_
  refine (hq.pull r).vec fun _ l hj ↦ ?_
  have hb := (ht.pull (l.trans r)).plus (disjointPathsForBatch_aux_groupAt _ hj) (((hg.pull r).get ha).pull l)
  exact (hq.pull (l.trans r)).packIndex (((hd.pull r).get ha).pull l) hb

private theorem disjointPathsForBatch_aux_cyclePrice {d : ∀ i, Fin (e i) → ℚ}
    (hq : SP E (fun i ↦ .idx (q i))) (hc : SP E (fun i ↦ .rats (d i))) :
    SP E (fun i ↦ .rats (disjointPathsForBatch_aux_CycleLift.price (q := q i) (d i))) := by
  refine Run.gridBlock (x := fun i a _ ↦ .rat (d i a)) ?_ hq
  exact hc.len.vec fun _ r ha ↦ (hq.pull r).vec fun _ l _ ↦
    (((hc.pull r).entry ha).pull l)

variable {t : ∀ i, G i} (hx : SP E (fun i ↦ .element (g i) (t i)))

include ht hg hx

private theorem disjointPathsForBatch_aux_cycleIndexed {l : ∀ i, List (Fin (e i))}
    (hl : SP E (fun i ↦ .pathIds (l i))) :
    SP E (fun i ↦ .pathIds (indexed (g i) (D i) (l i) (t i))) := by
  simp only [Value.pathIds,disjointPathsForBatch_aux_indexed_array,Value.list_fn]
  refine hl.len.vec fun _ r ha ↦ ?_
  have hv := (ht.pull r).pathGain ((hl.pull r).listTake ha) (hg.pull r)
  exact (ht.snd.len.pull r).packIndex ((hl.pull r).listGet (i := fun i ↦ i.2) ha)
    ((ht.pull r).plus (hx.pull r) hv)

include hs in
private theorem disjointPathsForBatch_aux_cycleRebase {C : ∀ i, SimpleCycle (D i)} {v : ∀ i, Fin (n i)}
    (hl : SP E (fun i ↦ .pathIds (C i).arcs))
    (hv : SP E (fun i ↦ .idx (v i).val))
    (h : ∀ i, RootedAt (D i).tail (C i).arcs (v i)) :
    SP E (fun i ↦ .disjointPathsForBatch_aux_route (rebase (g i) (C i) (h i) (t i))) := by
  have hq := ht.snd.len
  have hu := ht.plus hx (ht.pathGain hl hg)
  exact (hq.packIndex hv hx).both ((hq.packIndex hv hu).both
    (disjointPathsForBatch_aux_cycleIndexed ht hg hx (disjointPathsForBatch_aux_turnAt hs hl hv h)))

end GroupSFM.Machine.Run

end GroupOptimization

namespace GroupOptimization.GroupConstrainedIP

open Polyhedra Matrix IP GroupSFM GroupSFM.Machine
open scoped Classical

open GainGraphs NetworkOpt

variable {Γ : Type} [AddCommGroup Γ] {n e k : ℕ}

/-- Appendix F.1. An arc of the lift is an original arc and the group element at its tail. -/
def liftGraph (D : NetworkOpt.Digraph Γ n e) : GainMultidigraph (Fin n × Γ) (Fin e × Γ) Unit where
  tail a := (D.tail a.1, a.2)
  head a := (D.head a.1, a.2 + D.gain a.1)
  gain _ := ()

/-- Appendix F.1. The reference order begins at the chosen starting vertex. -/
def refIndex {D : NetworkOpt.Digraph Γ n e} (R : SimpleCycle D) (x : Fin n) :=
  (R.arcs.map D.tail).idxOf x

/-- Claim F.A. The prefix gain g_R(x) in the reference order preceding the claim. -/
def refGain {D : NetworkOpt.Digraph Γ n e} (R : SimpleCycle D) (x : Fin n) :=
  ((R.arcs.take (refIndex R x)).map D.gain).sum

/-- Claim F.A. Scan the weighted list in order and take every cycle disjoint from
those already selected. Assign each cycle to a common vertex with a selected cycle. -/
def Assignment {D : NetworkOpt.Digraph Γ n e} (U : CycleList D)
    (selected : Finset (Fin U.count)) (v : Fin U.count → Fin n) :=
  (∀ i, i ∈ selected ↔
    ∀ j ∈ selected, j < i → Disjoint (U.C i).verts (U.C j).verts) ∧
  ∀ i, v i ∈ (U.C i).verts ∧ ∃ j ∈ selected, v i ∈ (U.C j).verts

/-- Claim F.A. Vertex interval [l,u) in the linear order starting at the opening of R. -/
def refInterval {D : NetworkOpt.Digraph Γ n e} (R : SimpleCycle D) (l u : ℕ) :=
  R.verts.filter fun x ↦ l ≤ refIndex R x ∧ refIndex R x < u

/-- Claim F.A. The interval ends at the first vertex bringing the mass to J′.
The endpoint u is one past that vertex. -/
def FirstThreshold {D : NetworkOpt.Digraph Γ n e} (R : SimpleCycle D)
    (mass : Fin n → ℚ) (J' l u : ℕ) :=
  let weight := fun t ↦ ∑ x ∈ refInterval R l t, mass x
  l < u ∧ u ≤ R.arcs.length ∧ (J' : ℚ) ≤ weight u ∧ weight u ≤ J' + (1 : ℚ) ∧
    ∀ t, l ≤ t → t < u → weight t < (J' : ℚ)

/-- Claim F.A. A heavy member R of the greedy sublist receives at most one unit
per vertex. Cut (κ+1)J intervals from the beginning of R, then select one full
batch of J consecutive intervals. The assignment determines the lift's starts. -/
def Batch (P : PricedGraph Γ n e) (R : SimpleCycle P.D) (a : ℚ) (m κ : ℕ)
    (B : Fin (batchSize m κ) → Finset (Fin n)) (U : CycleList P.D)
    (v : Fin U.count → Fin n) :=
  let J := batchSize m κ
  let J' := batchMass m κ
  let mass := fun x ↦ ∑ i with v i = x, U.mass.val i
  Light P ⊥ a (Ξ₂ m κ) U ∧
  (∃ selected, Assignment U selected v ∧ selected.card ≤ κ ∧ ∃ i ∈ selected, U.C i = R) ∧
  (∀ x, mass x ≤ 1) ∧ (((κ+1)*J*(J'+1) : ℕ) : ℚ) < ∑ x ∈ R.verts, mass x ∧
  ∃ (cut : ℕ → ℕ) (b : ℕ), cut 0 = 0 ∧ b ≤ κ ∧
    (∀ i < (κ+1)*J, FirstThreshold R mass J' (cut i) (cut (i+1))) ∧
    ∀ i, B i = refInterval R (cut (b*J+i.val)) (cut (b*J+i.val+1))

/-- Claim F.A. Supply the priced graph, threshold a, reference cycle, batch intervals,
weighted cycles and assigned vertex of each cycle, in that order. -/
def batchInput {m κ : ℕ} (g : Fin k ≃ Γ) (P : PricedGraph Γ n e)
    (R : SimpleCycle P.D) (a : Fractions 1) (B : Fin (batchSize m κ) → Finset (Fin n))
    (U : CycleList P.D) (v : Fin U.count → Fin n) : Value :=
  .pair (.pricedGraph g P) (.pair (.fractions a) (.pair
    (.ofList (fun j ↦ .idx j.val) R.arcs) (.pair
      (.vec (batchSize m κ) fun i ↦ .mask (B i))
      (.pair (cyclesInput U) (.vec U.count fun i ↦ .idx (v i).val)))))

/-- Claim F.A. A lifted arc records the original arc and its starting group element.
Each path lists these arcs in traversal order. -/
def liftedPathOutput {D : NetworkOpt.Digraph Γ n e} {r : ℕ}
    (g : Fin k ≃ Γ) (L : ArcLinkage (liftGraph D) r) : Value :=
  .vec r fun i ↦ .ofList (fun a ↦ .pair (.idx a.1.val) (.groupIndex g a.2)) (L.path i).arcs

/-!
### Greedy pairing across intervals

Index each pair by its earlier and later paths. The accounting identity
charges the matched mass at each end to the decrease in the corresponding
residual mass. Applying it to an interval detects an exhausted interval.
Applying it to vertex visits bounds the load of the spliced walks.
-/

namespace disjointPathsForBatch_aux_Pairing

open Finset Graphic.Grid GroupSFM.Schrijver
open disjointPathsForBatch_aux_Routing disjointPathsForBatch_aux_Batches

variable {t J : ℕ} (w : Fin t → ℚ) (R : Fin (t*t) → Prop)

/-- Scan the ordered pairs. Only pairs in the prescribed order with a common
lifted vertex are eligible. Each match removes the same amount at both ends. -/
def amount (x : Fin t → ℚ) (p : Fin (t*t)) : ℚ :=
  if R p then min (x (row p)) (x (col p)) else 0

def step (p : Fin (t*t)) (x : Fin t → ℚ) (i : Fin t) :=
  x i - (if i = row p then amount R x p else 0) -
    (if i = col p then amount R x p else 0)

def residual : ℕ → Fin t → ℚ
  | 0 => w
  | k+1 => if h : k < t*t then step R ⟨k,h⟩ (residual k) else residual k

def matched (p : Fin (t*t)) := amount R (residual w R p.val) p

def finalMass := residual w R (t*t)

private theorem disjointPathsForBatch_aux_update (p : Fin (t*t)) :
    residual w R (p.val+1) = step R p (residual w R p.val) := by
  rw [residual,dite_eq_left p.isLt]

variable {w R}
structure Valid (w : Fin t → ℚ) (R : Fin (t*t) → Prop) : Prop where
  range : ∀ i, 0 ≤ w i ∧ w i ≤ 1
  ne : ∀ p, R p → row p ≠ col p

namespace Valid

variable (h : Valid w R)
include h

private theorem disjointPathsForBatch_aux_bounds (k : ℕ) (i : Fin t) :
    0 ≤ residual w R k i ∧ residual w R k i ≤ 1 ∧
    Clears (denominators w) (residual w R k i) := by
  induction k generalizing i with
  | zero => exact ⟨(h.range i).1,(h.range i).2,denominator_clears w i⟩
  | succ k ih =>
    rw [residual]
    split
    · rename_i hk
      let p : Fin (t*t) := ⟨k,hk⟩
      have ha : Clears (denominators w) (amount R (residual w R k) p) := by
        rw [amount,min_def]
        split_ifs
        · exact (ih _).2.2
        · exact (ih _).2.2
        · exact Clears.zero _
      refine ⟨?_,?_,?_⟩
      · have hn := h.ne p
        change 0 ≤ step R p (residual w R k) i
        have hl := (ih i).1
        by_cases hr : R p
        · have ne := hn hr
          by_cases a : i = row p
          · subst i
            simp [step,amount,hr,ne]
          by_cases b : i = col p
          · subst i
            simp [step,amount,hr,ne.symm]
          simpa [step,a,b] using hl
        simpa [step,amount,hr] using hl
      · have ha' : 0 ≤ amount R (residual w R k) p := by
          unfold amount
          split
          · exact le_min (ih _).1 (ih _).1
          exact le_rfl
        refine le_trans ?_ (ih i).2.1
        unfold step
        exact (sub_le_self _ (by split; exact ha'; exact le_rfl)).trans
          (sub_le_self _ (by split; exact ha'; exact le_rfl))
      · unfold step
        exact ((ih i).2.2.sub (by split; exact ha; exact Clears.zero _)).sub
          (by split; exact ha; exact Clears.zero _)
    exact ih i

private theorem disjointPathsForBatch_aux_nonneg (p : Fin (t*t)) : 0 ≤ matched w R p := by
  unfold matched amount
  split
  · exact le_min (h.disjointPathsForBatch_aux_bounds _ _).1 (h.disjointPathsForBatch_aux_bounds _ _).1
  exact le_rfl

private theorem disjointPathsForBatch_aux_down (i : Fin t) : Antitone (fun k ↦ residual w R k i) := by
  apply antitone_nat_of_succ_le
  intro k
  rw [residual]
  split
  · rename_i hk
    have hm := h.disjointPathsForBatch_aux_nonneg ⟨k,hk⟩
    unfold step
    exact (sub_le_self _ (by split; exact hm; exact le_rfl)).trans
      (sub_le_self _ (by split; exact hm; exact le_rfl))
  exact le_rfl

private theorem disjointPathsForBatch_aux_survives {i : Fin t} (hi : 0 < finalMass w R i) : 0 < w i :=
  hi.trans_le (h.disjointPathsForBatch_aux_down i (Nat.zero_le _))

private theorem disjointPathsForBatch_aux_exhausted (p : Fin (t*t)) (hp : R p) :
    ¬ (0 < finalMass w R (row p) ∧ 0 < finalMass w R (col p)) := by
  rintro ⟨ha,hb⟩
  have a := ha.trans_le (h.disjointPathsForBatch_aux_down _ p.isLt)
  have b := hb.trans_le (h.disjointPathsForBatch_aux_down _ p.isLt)
  simp only [disjointPathsForBatch_aux_update,step,amount,ite_eq_left hp,ite_true,ite_eq_right (h.ne p hp),
    ite_eq_right (h.ne p hp).symm,sub_zero] at a b
  rcases le_total (residual w R p.val (row p)) (residual w R p.val (col p)) with he|he
  · rw [min_eq_left he,sub_self] at a
    exact lt_irrefl _ a
  rw [min_eq_right he,sub_self] at b
  exact lt_irrefl _ b

private theorem disjointPathsForBatch_aux_width (k : ℕ) :
    (Value.rats (residual w R k)).width ≤ 2 * (t * (Value.rats w).width + 1) + 1 := by
  have hd := denominator_size (f := w) (Fintype.card_fin t).le (Value.rats_entry w)
  refine Value.rats_width fun i ↦ ?_
  obtain ⟨lo,hi,hc⟩ := h.disjointPathsForBatch_aux_bounds k i
  exact (hc.unit_size (denominator_pos w) lo hi).trans (by omega)

end Valid

/-- Charge a matched amount once to each of the two participating paths. -/
private theorem disjointPathsForBatch_aux_account (w : Fin t → ℚ) (R : Fin (t*t) → Prop) (f : Fin t → ℚ) :
    ∑ p, matched w R p * (f (row p) + f (col p)) =
      ∑ i, (w i - finalMass w R i) * f i := by
  let F := fun k ↦ ∑ i, residual w R k i * f i
  calc
    _ = ∑ p : Fin (t*t), (F p.val - F (p.val+1)) := by
      apply sum_congr rfl
      intro p _
      simp only [F,disjointPathsForBatch_aux_update,step,sub_mul,sum_sub_distrib,ite_mul,zero_mul]
      simp only [sum_ite_eq',mem_univ,ite_true,matched]
      ring
    _ = F 0 - F (t*t) := by rw [← sum_range_sub' F (t*t), ← Fin.sum_univ_eq_sum_range]
    _ = _ := by simp only [F,residual,finalMass,sub_mul,sum_sub_distrib]

variable {D : NetworkOpt.Digraph Unit n e}
  (P : Fin t → Walk D) (tag : Fin t → Fin J)

def conflict (p : Fin (t*t)) :=
  tag (row p) < tag (col p) ∧ ¬ (P (col p)).verts.Disjoint (P (row p)).verts

def groupMass (w : Fin t → ℚ) (j : Fin J) :=
  ∑ p, if tag (row p) = j then matched w (conflict P tag) p else 0

def later (S : Fin J → Finset (Fin n)) (j : Fin J) :=
  univ.filter fun v ↦ ∃ k, j < k ∧ v ∈ S k

structure Offers (S T : Fin J → Finset (Fin n)) (c : Fin e → ℚ) (a : ℚ)
    (P : Fin t → Walk D) (tag : Fin t → Fin J) (w : Fin t → ℚ) : Prop where
  nonneg : ∀ i, 0 ≤ c i
  pos : 0 < a
  unit : ∀ i, 0 ≤ w i ∧ w i ≤ 1
  ends : ∀ i, 0 < w i → (P i).start ∈ S (tag i) ∧ (P i).finish ∈ T (tag i)
  cheap : ∀ i, ((P i).arcs.map c).sum ≤ a
  simple : ∀ i, (P i).verts.Nodup
  full : ∀ j, (J:ℚ)^2 + 1 ≤ ∑ i, if tag i = j then w i else 0
  capacity : ∀ v, ∑ i, w i * visits (P i) v ≤ 1

variable {P tag} {S T : Fin J → Finset (Fin n)} {c : Fin e → ℚ} {a : ℚ}

/-- Retain a prescribed amount of mass in a finite family. Take whole
weights until the remaining quota fits in the next weight. -/
private theorem disjointPathsForBatch_aux_retain {α : Type*} (b : α → ℚ)
    (hb : ∀ p, 0 ≤ b p) (s : Finset α) (q : ℚ) (hq : 0 ≤ q) (hs : q ≤ ∑ p ∈ s, b p) :
    ∃ z : α → ℚ, (∀ p, 0 ≤ z p) ∧ (∀ p, z p ≤ b p) ∧ ∑ p ∈ s, z p = q := by
  classical
  induction s using Finset.induction_on generalizing q with
  | empty =>
    rw [sum_empty] at hs
    exact ⟨fun _ ↦ 0,fun _ ↦ le_rfl,hb,sum_empty.trans (le_antisymm hq hs)⟩
  | @insert p s hp ih =>
    rw [sum_insert hp] at hs
    let r := min (b p) q
    have hr : q - r ≤ ∑ j ∈ s, b j := by
      unfold r
      rcases le_total (b p) q with h|h
      · rw [min_eq_left h]
        linarith
      rw [min_eq_right h,sub_self]
      exact sum_nonneg fun j _ ↦ hb j
    obtain ⟨z,hz,le,total⟩ := ih (q-r) (sub_nonneg.mpr (min_le_right _ _)) hr
    refine ⟨fun i ↦ if i = p then r else z i,fun i ↦ ?_,fun i ↦ ?_,?_⟩
    · dsimp only
      split
      · exact le_min (hb p) hq
      exact hz _
    · dsimp only
      split
      · subst i
        exact min_le_left _ _
      exact le _
    rw [sum_insert hp,ite_eq_left (rfl : p = p)]
    have eq : ∑ i ∈ s, (if i = p then r else z i) = ∑ i ∈ s, z i :=
      sum_congr rfl fun i hi ↦ ite_eq_right (ne_of_mem_of_not_mem hi hp)
    rw [eq,total]
    ring

namespace Offers
variable (H : Offers S T c a P tag w)
include H

private theorem disjointPathsForBatch_aux_valid : Valid w (conflict P tag) :=
  ⟨H.unit,fun _ hp he ↦ hp.1.ne (congrArg tag he)⟩

private theorem disjointPathsForBatch_aux_available (small : ¬ ∃ j, (J:ℚ) ≤ groupMass P tag w j) (j : Fin J) :
    ∃ i, tag i = j ∧ 0 < finalMass w (conflict P tag) i := by
  let R := conflict P tag
  have low : ∑ p, matched w R p ≤ (J:ℚ)^2 := by
    calc
      _ = ∑ l, groupMass P tag w l := by unfold groupMass; rw [sum_comm]; simp [R]
      _ ≤ ∑ _ : Fin J, (J:ℚ) := sum_le_sum fun k _ ↦ (not_le.mp fun b ↦ small ⟨k,b⟩).le
      _ = _ := by simp [pow_two]
  by_contra! h
  let f := fun i ↦ if tag i = j then (1:ℚ) else 0
  have bound : (J:ℚ)^2 + 1 ≤ ∑ p, matched w R p := by
    apply (H.full j).trans
    calc
      _ = ∑ i, (w i - finalMass w R i) * f i := by
        refine sum_congr rfl fun i _ ↦ ?_
        by_cases he : tag i = j
        · have hz := le_antisymm (h i he) (H.disjointPathsForBatch_aux_valid.disjointPathsForBatch_aux_bounds (t*t) i).1
          simp [he,f,show finalMass w R i = 0 from hz]
        simp [he,f]
      _ ≤ _ := by
        rw [← disjointPathsForBatch_aux_account]
        refine sum_le_sum fun p _ ↦ ?_
        by_cases hp : R p
        · apply mul_le_of_le_one_right (H.disjointPathsForBatch_aux_valid.disjointPathsForBatch_aux_nonneg p)
          have hn := hp.1.ne
          unfold f
          split_ifs <;> norm_num; grind
        simp [matched,amount,hp]
  linarith

private theorem disjointPathsForBatch_aux_direct {f : Fin J → Fin t}
    (hf : ∀ j, tag (f j) = j ∧ 0 < finalMass w (conflict P tag) (f j)) :
    (∀ i, (P (f i)).start ∈ S i ∧ (P (f i)).finish ∈ T i) ∧
    (∀ i, (P (f i)).verts.Nodup) ∧ Pairwise (fun i j ↦ (P (f i)).verts.Disjoint (P (f j)).verts) ∧
     cost (P ∘ f) c ≤ 2 * (J:ℚ) * a := by
  have he (j) : (P (f j)).start ∈ S j ∧ (P (f j)).finish ∈ T j := by
    have h := H.ends (f j) (H.disjointPathsForBatch_aux_valid.disjointPathsForBatch_aux_survives (hf j).2)
    rwa [(hf j).1] at h
  have hd (i j) (hij : i < j) : (P (f j)).verts.Disjoint (P (f i)).verts := by
    by_contra hn
    have h : conflict P tag (pack (f i) (f j)) := by
      simpa only [conflict,row_pack,col_pack,(hf i).1,(hf j).1] using And.intro hij hn
    apply H.disjointPathsForBatch_aux_valid.disjointPathsForBatch_aux_exhausted _ h
    simpa only [row_pack,col_pack] using And.intro (hf i).2 (hf j).2
  refine ⟨he,fun i ↦ H.simple _,fun i j hij ↦ ?_,?_⟩
  · rcases lt_or_gt_of_ne hij with h|h
    · exact (hd _ _ h).symm
    exact hd _ _ h
  calc
    _ ≤ ∑ _ : Fin J, a := sum_le_sum fun _ _ ↦ H.cheap _
    _ = (J:ℚ)*a := by simp
    _ ≤ _ := by have := H.pos; nlinarith [show 0 ≤ (J:ℚ) * a by positivity]

/-- Splice the pairs in one group after retaining exactly J units.
Counting all visits bounds the load even before deleting closed subwalks. -/
private theorem disjointPathsForBatch_aux_fractional {j : Fin J} (hj : (J:ℚ) ≤ groupMass P tag w j) :
    ∃ x, Port.Assignment D (later S j) (T j) J x ∧
      Port.fee c ⬝ᵥ x ≤ 2 * (J:ℚ) * a := by
  let R := conflict P tag
  let b := matched w R
  let B := univ.filter (fun p ↦ tag (row p) = j ∧ 0 < b p)
  have eq : ∑ p : B, b p.val = groupMass P tag w j := by
    change ∑ p ∈ B.attach, b p.val = _
    rw [Finset.sum_attach B b]
    unfold B groupMass
    rw [sum_filter]
    refine sum_congr rfl fun p _ ↦ ?_
    have hn : 0 ≤ b p := H.disjointPathsForBatch_aux_valid.disjointPathsForBatch_aux_nonneg p
    change _ = if tag (row p) = j then b p else 0
    split_ifs <;> grind
  have hp (p : B) : tag (row p.val) = j ∧ 0 < b p.val := (mem_filter.mp p.property).2
  obtain ⟨z,hz,le,hv⟩ := disjointPathsForBatch_aux_retain (fun p : B ↦ b p.val)
    (fun p ↦ (hp p).2.le) univ J (by positivity) (hj.trans_eq eq.symm)
  have assigned (p : B) : R p.val ∧ 0 < w (row p.val) ∧ 0 < w (col p.val) := by
    have hb : 0 < amount R (residual w R p.val.val) p.val := (hp p).2
    unfold amount at hb
    split at hb
    · exact ⟨‹R _›,(lt_min_iff.mp hb).1.trans_le
      (H.disjointPathsForBatch_aux_valid.disjointPathsForBatch_aux_down _ (Nat.zero_le _)),
        (lt_min_iff.mp hb).2.trans_le (H.disjointPathsForBatch_aux_valid.disjointPathsForBatch_aux_down _ (Nat.zero_le _))⟩
    exact (lt_irrefl _ hb).elim
  choose W hu ht hc hl using fun p : B ↦ disjointPathsForBatch_aux_splice H.nonneg _ _ (assigned p).1.2
  have hf : Fractional (later S j) (T j) c J (2 * (J:ℚ) * a) W z := by
    refine ⟨hz, fun p ↦ ?_,fun p ↦ ?_,hv,fun v ↦ ?_,?_⟩
    · rw [hu]
      exact mem_filter.mpr ⟨mem_univ _,_,(hp p).1 ▸ (assigned p).1.1,
        (H.ends _ (assigned p).2.2).1⟩
    · rw [ht,← (hp p).1]
      exact (H.ends _ (assigned p).2.1).2
    · let f := fun i ↦ visits (P i) v
      have hn (i) : 0 ≤ f i := disjointPathsForBatch_aux_visits_pos _ _
      calc
        _ ≤ ∑ p : B, b p.val * (f (row p.val) + f (col p.val)) := by
          refine sum_le_sum fun p _ ↦ mul_le_mul (le p) ?_ (disjointPathsForBatch_aux_visits_pos _ _) (hp p).2.le
          rw [add_comm]
          exact hl p v
        _ ≤ ∑ p, b p * (f (row p) + f (col p)) :=
          disjointPathsForBatch_aux_inj_bound (f := fun p : B ↦ p.val) Subtype.val_injective
            (fun p ↦ b p * (f (row p) + f (col p)))
            (fun p ↦ mul_nonneg (H.disjointPathsForBatch_aux_valid.disjointPathsForBatch_aux_nonneg _) (add_nonneg (hn _) (hn _)))
        _ = _ := disjointPathsForBatch_aux_account w R f
        _ ≤ ∑ i, w i * f i := sum_le_sum fun i _ ↦
          mul_le_mul_of_nonneg_right
            (sub_le_self _ (H.disjointPathsForBatch_aux_valid.disjointPathsForBatch_aux_bounds _ _).1) (hn _)
        _ ≤ 1 := H.capacity _
    calc
      _ ≤ ∑ p, z p * (a+a) := sum_le_sum fun p _ ↦ mul_le_mul_of_nonneg_left
        ((hc p).trans (add_le_add (H.cheap _) (H.cheap _))) (hz p)
      _ = _ := by rw [← sum_mul,hv]; ring
  exact ⟨_,Port.disjointPathsForBatch_aux_filled hf,Port.disjointPathsForBatch_aux_filled_cost hf⟩

end Offers

/-- The scan stores the amount matched on each pair already processed. -/
def journal (w : Fin t → ℚ) (R : Fin (t*t) → Prop) (k : ℕ) (p : Fin (t*t)) :=
  if p.val < k then matched w R p else 0

def scan (w : Fin t → ℚ) (R : Fin (t*t) → Prop) (k : ℕ) :=
  Value.pair (.rats (residual w R k)) (.rats (journal w R k))

def ledger (w : Fin t → ℚ) (R : Fin (t*t) → Prop) :=
  Value.pair (.rats (finalMass w R)) (.rats (matched w R))

private theorem disjointPathsForBatch_aux_journalStep (w : Fin t → ℚ) (R : Fin (t*t) → Prop)
    (p q : Fin (t*t)) : journal w R (p.val+1) q =
      if q = p then matched w R p else journal w R p.val q := by
  by_cases he : q = p
  · simp [he,journal]
  have hn : q.val ≠ p.val := mt Fin.ext he
  rw [ite_eq_right he]
  unfold journal
  split_ifs <;> first | rfl | omega

private theorem disjointPathsForBatch_aux_journalWidth (h : Valid w R) (k : ℕ) :
    (Value.rats (journal w R k)).width ≤ 2 * (t * (Value.rats w).width + 1) + 1 := by
  refine Value.rats_width fun p ↦ ?_
  have hq (i) := (Value.rats_entry (residual w R p.val) i).trans
    (h.disjointPathsForBatch_aux_width p.val)
  unfold journal matched amount
  rw [min_def]
  split_ifs <;> first | exact hq _ | change 2 ≤ _; omega

section
variable {Ω : Type*} {E : Env Ω} {n e t J : Ω → ℕ} {D : ∀ i, NetworkOpt.Digraph Unit (n i) (e i)}
    {P : ∀ i, Fin (t i) → Walk (D i)}
    {tag : ∀ i, Fin (t i) → Fin (J i)} {w : ∀ i, Fin (t i) → ℚ}
    {R : ∀ i, Fin (t i*t i) → Prop}

private theorem disjointPathsForBatch_aux_scanStorage {k : Ω → ℕ} (ht : Time E.N t) (h : ∀ i, Valid (w i) (R i))
    (hw : Small E.N E.pre (fun i ↦ (Value.rats (w i)).width)) :
    Storage E k (fun i j ↦ scan (w i) (R i) j) (fun _ _ _ ↦ True) := by
  constructor
  · simp only [scan,Value.words,Value.rats_words]
    have ht' := ht.mul ht
    exact ((((ht.add ht).add (.const 1)).add ((ht'.add ht').add (.const 1))).add (.const 1)).pull Sigma.fst
  · have bound := ((Small.const 2).mul (((Small.of_time ht).mul hw).add (.const 1))).add (.const 1)
    exact ((bound.pull Sigma.fst).restrict fun _ _ t ↦ t.1).mono fun i ↦
      max_le ((h i.1).disjointPathsForBatch_aux_width _)
        (disjointPathsForBatch_aux_journalWidth (h i.1) _)

private theorem disjointPathsForBatch_aux_amountCode {p : ∀ i, Fin (t i*t i)}
    (hw : SP E (fun i ↦ .rats (w i)))
    (hr : SP E (fun i ↦ .vec (t i*t i) fun j ↦ .bit (decide (R i j))))
    (hp : SP E (fun i ↦ .idx (p i).val)) :
    SP E (fun i ↦ .rat (amount (R i) (w i) (p i))) := by
  have ht := hw.len
  exact (hr.get hp).iteQ ((hw.entry (ht.gridRow ht hp)).minQ
    (hw.entry (ht.unpackVertex ht hp))) (Run.zeroQ E)

private theorem disjointPathsForBatch_aux_scanCode (hw : SP E (fun i ↦ .rats (w i)))
    (hr : SP E (fun i ↦ .vec (t i*t i) fun j ↦ .bit (decide (R i j))))
    (h : ∀ i, Valid (w i) (R i)) :
    SP E (fun i ↦ ledger (w i) (R i)) := by
  refine hr.share fun F l hrel _ ↦ ?_
  refine (hw.pull l).share fun G r hx hb ↦ ?_
  have initial : SP G (fun i ↦ .rats (journal (w i) (R i) 0)) :=
    (hrel.len.pull r).vector fun C _ _ ↦ (Run.zeroQ C).congr fun _ ↦ by simp [journal]
  have run : SP G (fun i ↦ scan (w i) (R i) (t i*t i)) := by
    refine (hrel.len.pull r).fold (s := fun i j ↦ scan (w i) (R i) j) (hx.both initial)
      (disjointPathsForBatch_aux_scanStorage hx.len.idx_time h hb) ?_
    intro B f hp state
    let p := fun i : Steps (fun i ↦ t i*t i) ↦ i.2
    have hy := state.fst
    have hm := disjointPathsForBatch_aux_amountCode hy (hrel.pull (f.trans r)) hp
    have ha := hy.len.gridRow hy.len hp
    have hd := hy.len.unpackVertex hy.len hp
    have hs : SP B (fun i ↦ .rats (step (R i.1) (p i) (residual (w i.1) (R i.1) i.2.val))) := by
      refine hy.len.vector fun C k hj ↦ ?_
      exact (((hy.pull k).entry hj).subQ
        ((hj.eqFin (ha.pull k)).iteQ (hm.pull k) (Run.zeroQ C))).subQ
          ((hj.eqFin (hd.pull k)).iteQ (hm.pull k) (Run.zeroQ C))
    have hs' : SP B (fun i ↦ .rats (residual (w i.1) (R i.1) (i.2.val+1))) :=
      hs.congr fun i ↦ congrArg Value.rats (disjointPathsForBatch_aux_update _ _ (p i)).symm
    have hj : SP B (fun i ↦ .rats (journal (w i.1) (R i.1) (i.2.val+1))) := by
      refine state.snd.len.vector fun C k hq ↦ ?_
      exact ((hq.eqFin (hp.pull k)).iteQ (hm.pull k) ((state.snd.pull k).entry hq)).congr
        fun i ↦ congrArg Value.rat (disjointPathsForBatch_aux_journalStep _ _ _ _).symm
    exact hs'.both hj
  refine run.congr fun i ↦ ?_
  have eq : journal (w i) (R i) (t i*t i) = matched (w i) (R i) :=
    funext fun p ↦ ite_eq_left p.isLt
  rw [scan,eq]
  rfl

private theorem disjointPathsForBatch_aux_vertexMask (hn : SP E (fun i ↦ .idx (n i)))
    (ht : SP E (fun i ↦ .indices fun a ↦ ((D i).head a).val))
    {W : ∀ i, Walk (D i)} (hw : SP E (fun i ↦ .disjointPathsForBatch_aux_route (W i))) :
    SP E (fun i ↦ .mask (W i).verts.toFinset) := by
  have hv : SP E (fun i ↦ .pathIds (W i).verts) :=
    (hw.fst.singleton (a := fun i ↦ (W i).start) (e := fun _ j ↦ .idx j.val)).append
      (hw.snd.snd.pathMap ht)
  exact hn.mask fun _ l hj ↦ ((hv.pull l).pathMem hj).iff fun _ ↦ List.mem_toFinset.symm

private theorem disjointPathsForBatch_aux_conflictCode (hn : SP E (fun i ↦ .idx (n i)))
    (ht : SP E (fun i ↦ .indices fun a ↦ ((D i).head a).val))
    (hp : SP E (fun i ↦ .disjointPathsForBatch_aux_routes (P i))) (hg : SP E (fun i ↦ .indices fun a ↦ (tag i a).val)) :
    SP E (fun i ↦ .vec (t i*t i) fun j ↦ .bit (decide (conflict (P i) (tag i) j))) := by
  refine (hp.len.mul hp.len).vec fun F l hj ↦ ?_
  have u := hp.len.pull l
  have ha := u.gridRow u hj
  have hb := u.unpackVertex u hj
  have hlt := ((hg.pull l).get ha).lt ((hg.pull l).get hb)
  have ma := disjointPathsForBatch_aux_vertexMask (hn.pull l) (ht.pull l) ((hp.pull l).get ha)
  have mb := disjointPathsForBatch_aux_vertexMask (hn.pull l) (ht.pull l) ((hp.pull l).get hb)
  exact (hlt.conj (mb.disjoint ma).neg).iff fun i ↦ by
    simp [conflict,Finset.disjoint_left,List.Disjoint]
    rfl

variable (hg : SP E (fun i ↦ .indices fun a ↦ (tag i a).val))
    (hj : SP E (fun i ↦ .idx (J i)))

include hg hj in
private theorem disjointPathsForBatch_aux_groupsCode
    (hm : SP E (fun i ↦ .rats (matched (w i) (conflict (P i) (tag i))))) :
    SP E (fun i ↦ .vec (J i) fun j ↦ .bit (decide ((J i:ℚ) ≤ groupMass (P i) (tag i) (w i) j))) := by
  refine hj.vec fun F l ha ↦ (hj.castQ.pull l).leQ (Q := fun _ _ ↦ True) ?_
  unfold groupMass
  refine (hm.len.pull l).sumQ (x := fun i p ↦ if tag i.1 (row p) = i.2 then
    matched (w i.1) (conflict (P i.1) (tag i.1)) p else 0) ?_
  intro B f hp
  have ht := hg.len.pull (f.trans l)
  exact (((hg.pull (f.trans l)).get (ht.gridRow ht hp)).eqFin (ha.pull f)).iteQ
    ((hm.pull (f.trans l)).entry hp) (Run.zeroQ B)

include hg hj in
private theorem disjointPathsForBatch_aux_directCode
    (hx : SP E (fun i ↦ .rats (finalMass (w i) (conflict (P i) (tag i)))))
    (ok : ∀ i j, ∃ k, tag i k = j ∧
    0 < finalMass (w i) (conflict (P i) (tag i)) k)
    (hp : SP E (fun i ↦ .disjointPathsForBatch_aux_routes (P i))) :
    SP E (fun i ↦ .disjointPathsForBatch_aux_routes (fun j ↦ P i (pick (ok i j)))) := by
  refine hj.vec fun F l hj' ↦ (hp.pull l).get (Q := fun _ _ ↦ True) (i := fun i ↦ pick (ok i.1 i.2)) ?_
  refine (hx.len.pull l).selectIndex (R := fun i k ↦ tag i.1 k = i.2 ∧
    0 < finalMass (w i.1) (conflict (P i.1) (tag i.1)) k) (fun i ↦ ok i.1 i.2) ?_
  intro B f hk
  exact (((hg.pull (f.trans l)).get hk).eqFin (hj'.pull f)).conj
    ((Run.zeroQ B).ltQ ((hx.pull (f.trans l)).entry hk))

private theorem disjointPathsForBatch_aux_laterCode {S : ∀ i, Fin (J i) → Finset (Fin (n i))} {j : ∀ i, Fin (J i)}
    (hn : SP E (fun i ↦ .idx (n i))) (hs : SP E (fun i ↦ .vec (J i) fun k ↦ .mask (S i k)))
    (hi : SP E (fun i ↦ .idx (j i).val)) :
    SP E (fun i ↦ .mask (later (S i) (j i))) := by
  refine hn.mask fun F l hv ↦ ?_
  refine ((hs.len.pull l).any (R := fun i k ↦ j i.1 < k ∧ i.2 ∈ S i.1 k) ?_).iff
    fun _ ↦ by simp [later]
  intro B f hk
  exact (((hi.pull l).pull f).lt hk).conj (((hs.pull (f.trans l)).get hk).mem (hv.pull f))

end

end disjointPathsForBatch_aux_Pairing

/-! ### Integral minimum-cost routing by Lemma 2.1 and total unimodularity -/

namespace disjointPathsForBatch_aux_LP

open Graphic Certificates Intervals disjointPathsForBatch_aux_Routing
open Displacement (negativeQ limitsQ pinned combine negative fixedDiag fixedRows)

variable {r s : ℕ}

namespace Network

variable (F : Flow r s)

def A := Graphic.incidence F.tail F.head
def lo := fun j ↦ some (F.lo j)
def hi := fun j ↦ some (F.hi j)
def M := system (A F) (lo F) (hi F)
def b := rhs F.balance (lo F) (hi F)

private theorem disjointPathsForBatch_aux_small (i j) : ((M F i j).natAbs).size ≤ 1 := by
  unfold M system
  cases i using Fin.addCases with
  | left i =>
    cases i using Fin.addCases <;>
      simp only [stack_left,stack_right,Matrix.neg_apply,A,Graphic.incidence,
        Polyhedra.Digraph.incidence] <;> split_ifs <;> decide
  | right i =>
    cases i using Fin.addCases <;>
      simp only [stack_left,stack_right,Matrix.neg_apply,limits,lo,hi,diagonal_apply,
        Option.isSome_some,ite_true] <;> split <;> decide

private theorem disjointPathsForBatch_aux_noRay {x : Vec ℚ s} (h : overQ (M F) *ᵥ x ≤ 0) : x = 0 := by
  have f := Displacement.homogeneous
    (⟨⟨A F,F.balance,lo F,hi F⟩,0,0,0⟩ : Instance r s Unit) h
  exact funext fun i ↦ le_antisymm (f.2.2 i _ rfl) (f.2.1 i _ rfl)

private theorem disjointPathsForBatch_aux_full : (overQ (M F)).rank = s := by
  have inj : Function.Injective (overQ (M F)).mulVec := by
    intro x y he
    apply sub_eq_zero.mp
    apply disjointPathsForBatch_aux_noRay F
    rw [mulVec_sub,he,sub_self]
  rw [Matrix.rank,LinearMap.finrank_range_of_inj
    (show Function.Injective (overQ (M F)).mulVecLin from inj),Module.finrank_pi,Fintype.card_fin]

private theorem disjointPathsForBatch_aux_eqn (x : Vec ℚ s) :
    overQ (A F) *ᵥ x = boundary F.tail F.head x := by
  ext i
  simp [overQ,A,Graphic.incidence,Polyhedra.Digraph.incidence,boundary_apply,
    send_apply,mulVec,dotProduct,sub_mul,ite_mul,Finset.sum_sub_distrib]

private theorem disjointPathsForBatch_aux_feasible {x : Vec ℚ s} :
    overQ (M F) *ᵥ x ≤ intVec ℚ (b F) ↔ F.Relaxed x := by
  rw [M,b,system,rhs,join_le,join_le,join_le,negativeQ,negativeQ,← le_antisymm_iff,disjointPathsForBatch_aux_eqn]
  simp only [Flow.Relaxed,Pi.le_def,limitsQ,lo,hi,Option.isSome_some,ite_true,
    Intervals.ends,intVec,Option.getD_some]

private theorem disjointPathsForBatch_aux_integral {x : Vec ℚ s} (h : Vertex (M F) (intVec ℚ (b F)) x) :
    ∃ z : Vec ℤ s, intVec ℚ z = x := by
  have tu : TotallyUnimodular (A F) := Polyhedra.incidence_tu ⟨F.head,F.tail⟩
  have he := ((disjointPathsForBatch_aux_eqn F x).trans ((disjointPathsForBatch_aux_feasible F).mp h.1).1)
  apply pinned tu he
  intro d hd hx
  have f : fixedRows (A F) F.balance x d := fun i _ ↦ congrFun hd i
  have g (t) : fixedRows (limits t) (Intervals.ends t) x d :=
    fixedDiag hx (fun j ↦ by split <;> simp) _
  exact h.2 d (combine (combine f (negative f)) (combine (negative (g (lo F))) (g (hi F))))

private theorem disjointPathsForBatch_aux_solve {c : Fractions s} {x : Vec ℚ s} (hx : F.Relaxed x)
    {out : Value} (h : LPReply (M F) (whole (b F)).val (opposite c).val out) :
    ∃ (z : Fractions s) (y : Value),
      out = .pair (.pair (.bit true) (.bit true)) (.pair (.fractions z) y) ∧
      F.Relaxed z.val ∧ (∃ u : Vec ℤ s, intVec ℚ u = z.val) ∧
      c.val ⬝ᵥ z.val ≤ c.val ⬝ᵥ x := by
  rw [whole_val,opposite_val] at h
  have le (y : Vec ℚ (r+r+(s+s))) (hy : 0 ≤ y) :
      ((overQ (M F))ᵀ *ᵥ y) ⬝ᵥ x ≤ intVec ℚ (b F) ⬝ᵥ y := by
    rw [mulVec_transpose,← dotProduct_mulVec,dotProduct_comm (intVec ℚ _)]
    exact dotProduct_le_dotProduct_of_nonneg_left ((disjointPathsForBatch_aux_feasible F).mpr hx) hy
  rcases h with ⟨y,_,hy,he,lt⟩|⟨z,d,_,_,hd,lt⟩|⟨z,y,e,hz,hy,he,hc,hv⟩
  · have h := le y.val hy
    rw [he,zero_dotProduct] at h
    exact (lt.not_ge h).elim
  · rw [disjointPathsForBatch_aux_noRay F hd,dotProduct_zero] at lt
    exact (lt_irrefl _ lt).elim
  refine ⟨z,_,e,(disjointPathsForBatch_aux_feasible F).mp hz,
    disjointPathsForBatch_aux_integral F (hv (disjointPathsForBatch_aux_full F)),?_⟩
  have h := le y.val hy
  rwa [he,← hc,neg_dotProduct,neg_dotProduct,neg_le_neg_iff] at h

end Network

open Network

variable {Ω : Type*} {E : Env Ω} {r s : Ω → ℕ} {F : ∀ i, Flow (r i) (s i)}
    {c : ∀ i, Fractions (s i)}

private theorem disjointPathsForBatch_aux_question
    (hs : SP E (fun i ↦ .indices fun a ↦ ((F i).tail a).val))
    (ht : SP E (fun i ↦ .indices fun a ↦ ((F i).head a).val))
    (hl : SP E (fun i ↦ .integerVector (F i).lo))
    (hu : SP E (fun i ↦ .integerVector (F i).hi))
    (hb : SP E (fun i ↦ .integerVector (F i).balance))
    (hc : SP E (fun i ↦ .fractions (c i))) :
    SP E (fun i ↦ lpInput (M (F i)) (whole (b (F i))) (opposite (c i)) 1) := by
  have ha : SP E (fun i ↦ .integerMatrix (A (F i))) := hb.len.disjointPathsForBatch_aux_flowIncidence hs ht
  obtain ⟨hm,hd⟩ := systemCode (M := fun i ↦ A (F i)) (L := fun i ↦ lo (F i))
    (U := fun i ↦ hi (F i)) ha hb hl.disjointPathsForBatch_aux_finiteEnds hu.disjointPathsForBatch_aux_finiteEnds
  have hw : SP E (fun i ↦ .fractions (whole (b (F i)))) :=
    hd.both (hd.len.vector fun D _ _ ↦ (Run.oneQ D).congr fun _ ↦ by simp [whole])
  exact (Run.one E).both (hm.both (hw.both ((negProgram hc.fst).both hc.snd)))

private theorem disjointPathsForBatch_aux_fractionValues (hc : SP E (fun i ↦ .fractions (c i))) :
    SP E (fun i ↦ .rats (c i).val) := by
  refine hc.fst.len.vector fun D l hj ↦ ?_
  exact ((hc.fst.pull l).entry hj).divQ ((hc.snd.pull l).entry hj) fun j ↦
    by exact_mod_cast ((c j.1).pos j.2).ne'

/-- Run the program of Lemma 2.1 on the bounded flow matrix, whose entries
are 0 and ±1. The cost vector passed to the maximizer is negated. -/
private theorem disjointPathsForBatch_aux_optimize {x : ∀ i, Vec ℚ (s i)}
    (hp : Act E (fun i ↦ lpInput (M (F i)) (whole (b (F i))) (opposite (c i)) 1))
    (hx : ∀ i, (F i).Relaxed (x i)) :
    ∃ z : ∀ i, Fractions (s i), Act E (fun i ↦ .fractions (z i)) ∧
      ∀ i, (F i).Relaxed (z i).val ∧ (∃ u : Vec ℤ (s i), intVec ℚ u = (z i).val) ∧
        (c i).val ⬝ᵥ (z i).val ≤ (c i).val ⬝ᵥ x i := by
  obtain ⟨q,d,e,h⟩ := linearProgramming
  let dim := fun i ↦ (r i+r i+(s i+s i)) + s i + 1
  let input := fun i ↦ lpInput (M (F i)) (whole (b (F i))) (opposite (c i)) 1
  choose costs out exec _ time bits reply using fun i ↦
    h _ _ 1 (M (F i)) (whole (b (F i))) (opposite (c i)) (disjointPathsForBatch_aux_small (F i))
  choose z y he hz using fun i ↦ Network.disjointPathsForBatch_aux_solve (F i) (hx i) (reply i)
  have size : Time E.N dim := by
    obtain ⟨_,run⟩ := hp
    refine run.out.1.mono fun i ↦ ?_
    simp only [lpInput,Value.fractions,Value.integerVector,Value.words,Value.rats_words]
    unfold dim
    omega
  obtain ⟨_,run⟩ := hp
  have call : Seed.Integral.Runs E.N E.pre input q out := by
    refine ⟨costs,exec,?_,?_⟩
    · exact ((size.add (.const 2)).pow d).mono fun i ↦ by simpa only [one_mul] using time i
    exact (((size.of_time.add run.out.2).add (.const 2)).pow e).mono fun i ↦ by
      simpa only [one_mul] using bits i
  have result : Act E out := ⟨_,run.comp call⟩
  rw [funext he] at result
  exact ⟨z,result.snd.fst,hz⟩

/-- The scale is displayed with a positive denominator. This supplies
the unit register for executing the arithmetic and indexing programs. -/
structure Access (E : Env Ω) : Prop where
  silent : ∀ i, E.oracle i = GroupSFM.Machine.silent
  source : Act E E.src
  unit : ∃ a : Ω → Fractions 1, Act E (fun i ↦ .fractions (a i))

private theorem Access.disjointPathsForBatch_aux_start (h : Access E) {x : Ω → Value} (hx : SP E x) : Act E x := by
  obtain ⟨_,ha⟩ := h.unit
  exact Act.begin h.silent h.source ha (fun _ ↦ Nat.one_pos) hx

private theorem Access.disjointPathsForBatch_aux_post (h : Access E) {x y : Ω → Value} (hx : Act E x)
    (body : ∀ B : Env Ω, Lift B E id → SP B x → SP B y) : Act E y := by
  obtain ⟨a,ha⟩ := h.unit
  obtain ⟨_,run⟩ := (h.source.pair ha).pair hx
  let B : Env Ω := ⟨E.oracle,E.N,fun i ↦ .pair (.pair (E.src i) (.fractions (a i))) (x i),
    E.pre,run.out.1,run.out.2⟩
  have hb : Act B (fun i ↦ .pair (.pair (E.src i) (.fractions (a i))) (x i)) := Act.arg B rfl
  have hs : Access B := ⟨h.silent,hb,a,hb.fst.snd⟩
  have hv : SP B (fun i ↦ .pair (.pair (E.src i) (.fractions (a i))) (x i)) := Run.arg _
  obtain ⟨_,tail⟩ := hs.disjointPathsForBatch_aux_start (body B ⟨fun _ ↦ rfl,rfl,fun _ _ h ↦ h,hv.fst.fst⟩ hv.snd)
  exact ⟨_,run.comp tail⟩

open disjointPathsForBatch_aux_Routing.Port

variable {n e J : Ω → ℕ} {D : ∀ i, NetworkOpt.Digraph Unit (n i) (e i)}
    {S T : ∀ i, Finset (Fin (n i))} {prices : ∀ i, Fractions (e i)}
    (hn : SP E (fun i ↦ .idx (n i)))
    (hs : SP E (fun i ↦ .indices fun a ↦ ((D i).tail a).val))
    (ht : SP E (fun i ↦ .indices fun a ↦ ((D i).head a).val))
    (hc : SP E (fun i ↦ .fractions (prices i)))
    (ha : SP E (fun i ↦ .mask (S i))) (hb : SP E (fun i ↦ .mask (T i)))
    (hj : SP E (fun i ↦ .idx (J i)))

include hn hs ht hc ha hb hj

private theorem disjointPathsForBatch_aux_portInput :
    SP E (fun i ↦ let F := job (D i) (S i) (T i) (J i)
      lpInput (M F) (whole (b F)) (opposite (pad (prices i) (n i + (n i+n i)))) 1) := by
  have hd := hn.disjointPathsForBatch_aux_portDemand hj
  have hu := appendProgram hc.fst.len.disjointPathsForBatch_aux_oneHeights
    (appendProgram ha.disjointPathsForBatch_aux_allowedHeights
      (appendProgram hb.disjointPathsForBatch_aux_allowedHeights hn.disjointPathsForBatch_aux_oneHeights))
  exact disjointPathsForBatch_aux_question (F := fun i ↦ job (D i) (S i) (T i) (J i)) (hn.disjointPathsForBatch_aux_portTails hs)
    ((hn.add (Run.one E)).disjointPathsForBatch_aux_shiftEndpoints (hn.disjointPathsForBatch_aux_portHeads ht))
      hu.len.zeroHeights hu
    (appendProgram hd (negProgram hd)) (hc.disjointPathsForBatch_aux_padFractions (hn.add (hn.add hn)))

private theorem disjointPathsForBatch_aux_paths {r : Ω → ℚ} (access : Access E)
    (hc' : ∀ i j, 0 ≤ (prices i).val j)
    (hf : ∀ i, ∃ x, Port.Assignment (D i) (S i) (T i) (J i) x ∧
      fee (prices i).val ⬝ᵥ x ≤ r i) :
    ∃ P : ∀ i, Fin (J i) → Walk (D i), Act E (fun i ↦ .disjointPathsForBatch_aux_routes (P i)) ∧
      ∀ i, Paths (S i) (T i) (P i) ∧ cost (P i) (prices i).val ≤ r i := by
  choose x hx bound using hf
  obtain ⟨z,hz,ok⟩ := disjointPathsForBatch_aux_optimize (F := fun i ↦ job (D i) (S i) (T i) (J i))
    (c := fun i ↦ pad (prices i) (n i + (n i+n i))) (x := x)
    (access.disjointPathsForBatch_aux_start (disjointPathsForBatch_aux_portInput hn hs ht hc ha hb hj))
      (fun i ↦ disjointPathsForBatch_aux_assigned.mpr (hx i))
  have h (i) := disjointPathsForBatch_aux_assigned.mp (ok i).1
  have bin (i) : Binary (z i).val := by
    obtain ⟨u,hu⟩ := (ok i).2.1
    intro a
    have lo := (h i).pos a
    have hi := (h i).fits a |>.trans (Int.cast_le.mpr (disjointPathsForBatch_aux_cap_le a))
    rw [← hu] at lo hi ⊢
    have lo' : 0 ≤ u a := by exact_mod_cast (show 0 ≤ (u a : ℚ) from lo)
    have hi' : u a ≤ 1 := by exact_mod_cast (show (u a : ℚ) ≤ ((1:ℤ):ℚ) from hi)
    rcases (show u a = 0 ∨ u a = 1 by omega) with e|e <;> simp [intVec,e]
  choose P he hp le using fun i ↦ (h i).disjointPathsForBatch_aux_paths (bin i) (hc' i)
  refine ⟨P,access.disjointPathsForBatch_aux_post hz ?_,fun i ↦ ⟨hp i,(le i).trans (le_trans ?_ (bound i))⟩⟩
  · intro B f hv
    exact Run.disjointPathsForBatch_aux_decomposePort (hn.pull f) (hs.pull f) (ht.pull f) (hj.pull f)
      (disjointPathsForBatch_aux_fractionValues hv) h bin he
  exact (show fee (prices i).val ⬝ᵥ (z i).val ≤ fee (prices i).val ⬝ᵥ x i by
    simpa only [disjointPathsForBatch_aux_pad_val,fee] using (ok i).2.2)

end disjointPathsForBatch_aux_LP

/-! ### From the batch input to ordered paths in the lift -/

namespace disjointPathsForBatch_aux_Batch

open Graphic.Grid Finset disjointPathsForBatch_aux_Routing disjointPathsForBatch_aux_CycleLift
  disjointPathsForBatch_aux_Pairing disjointPathsForBatch_aux_LP Certificates

structure Input where
  m : ℕ
  κ : ℕ
  n : ℕ
  e : ℕ
  k : ℕ
  G : Type
  [grp : AddCommGroup G]
  g : Fin k ≃ G
  P : PricedGraph G n e
  R : SimpleCycle P.D
  a : Fractions 1
  B : Fin (batchSize m κ) → Finset (Fin n)
  U : CycleList P.D
  v : Fin U.count → Fin n
  hk : k ≤ m
  nn : 0 ≤ P.price.val
  pos : 0 < a.val 0
  batch : Batch P R (a.val 0) m κ B U v

attribute [instance] Input.grp

namespace Input

variable (I : Input)

abbrev J := batchSize I.m I.κ
def src := packingInput I.m I.κ (batchInput (m := I.m) (κ := I.κ) I.g I.P I.R I.a I.B I.U I.v)
abbrev D := graph I.g I.P.D

def first (j : Fin I.J) : Finset (Node I.n I.k) :=
  univ.filter fun u ↦ Graphic.Grid.row u ∈ I.B j ∧ I.g (col u) = refGain I.R (row u)

def last (j : Fin I.J) : Finset (Node I.n I.k) :=
  univ.filter fun u ↦ Graphic.Grid.row u ∈ I.B j ∧ I.g (col u) ≠ refGain I.R (row u)

def costs : Fractions (I.e*I.k) :=
  ⟨fun i ↦ I.P.price.num (row i),fun i ↦ I.P.price.den (row i),fun i ↦ I.P.price.pos (row i)⟩

private theorem disjointPathsForBatch_aux_ordered {i j : Fin I.J} (h : i < j) {x y : Fin I.n}
    (hx : x ∈ I.B i) (hy : y ∈ I.B j) : refIndex I.R x < refIndex I.R y := by
  obtain ⟨_,_,_,_,cut,b,_,hb,hc,he⟩ := I.batch
  rw [he] at hx hy
  have left := (mem_filter.mp hx).2.2
  have right := (mem_filter.mp hy).2.1
  have hu : b*I.J + j.val < (I.κ+1)*I.J := by
    rw [Nat.succ_mul]
    have := Nat.mul_le_mul_right I.J hb
    have : j.val < I.J := j.isLt
    omega
  have mono : ∀ u v : ℕ, u ≤ v → v ≤ (I.κ+1)*I.J → cut u ≤ cut v := by
    intro u v huv
    induction huv with
    | refl => exact fun _ ↦ le_rfl
    | step h ih =>
      intro h'
      exact (ih (Nat.le_of_succ_le h')).trans (hc _ h').1.le
  exact left.trans_le ((mono _ _ (Nat.add_le_add_left h (b*I.J)) hu.le).trans right)

private theorem disjointPathsForBatch_aux_unique {i j : Fin I.J} {x} (hi : x ∈ I.B i) (hj : x ∈ I.B j) : i = j := by
  rcases lt_trichotomy i j with h|h|h
  · exact (lt_irrefl _ (I.disjointPathsForBatch_aux_ordered h hi hj)).elim
  · exact h
  exact (lt_irrefl _ (I.disjointPathsForBatch_aux_ordered h hj hi)).elim

private theorem disjointPathsForBatch_aux_full (j : Fin I.J) :
    (I.J:ℚ)^2 + 1 ≤ ∑ i, if I.v i ∈ I.B j then I.U.mass.val i else 0 := by
  obtain ⟨_,_,_,_,cut,b,_,hb,hc,he⟩ := I.batch
  have hu : b*I.J + j.val < (I.κ+1)*I.J := by
    rw [Nat.succ_mul]
    exact Nat.add_lt_add_of_le_of_lt (Nat.mul_le_mul_right I.J hb) j.isLt
  have hr : (I.J:ℚ)^2 + 1 ≤
      ∑ x ∈ I.B j, ∑ i with I.v i = x, I.U.mass.val i := by
    rw [he]
    simpa only [batchMass,Nat.cast_add,Nat.cast_pow,Nat.cast_one] using (hc _ hu).2.2.1
  apply hr.trans_eq
  simp only [sum_filter]
  rw [sum_comm]
  exact sum_congr rfl fun i _ ↦ by simp

private theorem disjointPathsForBatch_aux_owns (i : Fin I.U.count) : RootedAt I.P.D.tail (I.U.C i).arcs (I.v i) := by
  obtain ⟨_,h,_⟩ := I.batch.2.1
  simpa only [RootedAt.disjointPathsForBatch_aux_iff,SimpleCycle.verts,List.mem_toFinset] using (h.2 i).1

def path (i : Fin I.U.count) := rebase I.g (I.U.C i) (I.disjointPathsForBatch_aux_owns i) (refGain I.R (I.v i))

private theorem disjointPathsForBatch_aux_simple (i) : (I.path i).verts.Nodup :=
  disjointPathsForBatch_aux_rebase_simple _ _ _ _ (fun he ↦ (I.batch.1.1 i).1 (by simp [he]))

/-- Index the candidates by interval and cycle. An assignment has positive
mass at just its own interval, and has zero mass outside the batch. -/
abbrev count := I.J*I.U.count
def candidates (p : Fin I.count) := I.path (col p)
def tag (p : Fin I.count) : Fin I.J := row p
def weight (p : Fin I.count) :=
  if I.v (col p) ∈ I.B (row p) then I.U.mass.val (col p) else 0

private theorem disjointPathsForBatch_aux_capacity (v : Node I.n I.k) :
    ∑ p, I.weight p * visits (I.candidates p) v ≤ 1 := by
  have hv := I.batch.1.2.2 (row v)
  rw [sum_filter] at hv
  rw [sum_pack,sum_comm]
  refine (sum_le_sum fun i _ ↦ ?_).trans hv
  simp only [weight,candidates,row_pack,col_pack,disjointPathsForBatch_aux_visits_mem (I.disjointPathsForBatch_aux_simple i)]
  by_cases h : ∃ j, I.v i ∈ I.B j
  · obtain ⟨j,hj⟩ := h
    rw [sum_eq_single j]
    · rw [ite_eq_left hj]
      by_cases hmem : v ∈ (I.path i).verts
      · have hh : row v ∈ (I.U.C i).verts := disjointPathsForBatch_aux_rebase_projects _ _ _ _ hmem
        simp [hmem,hh]
      simp only [ite_eq_right hmem,mul_zero]
      split
      · exact (I.batch.1.1 i).2.2.le
      exact le_rfl
    · intro l _ hne
      simp [show I.v i ∉ I.B l from fun hl ↦ hne (I.disjointPathsForBatch_aux_unique hl hj)]
    simp
  push Not at h
  simp only [ite_eq_right (h _),zero_mul,sum_const_zero]
  split
  · exact (I.batch.1.1 i).2.2.le
  exact le_rfl

private theorem disjointPathsForBatch_aux_offers : Offers I.first I.last I.costs.val (I.a.val 0) I.candidates I.tag I.weight := by
  refine ⟨fun i ↦ I.nn (row i),I.pos,?_,?_,?_,fun i ↦ I.disjointPathsForBatch_aux_simple _,?_,
    I.disjointPathsForBatch_aux_capacity⟩
  · intro p
    unfold weight
    split
    · have h := I.batch.1.1 (col p)
      refine ⟨h.2.2.le,?_⟩
      apply le_trans _ (I.batch.2.2.1 (I.v (col p)))
      exact single_le_sum (fun i _ ↦ (I.batch.1.1 i).2.2.le) (mem_filter.mpr ⟨mem_univ _,rfl⟩)
    exact ⟨le_rfl,zero_le_one⟩
  · intro p hp
    have hm : I.v (col p) ∈ I.B (row p) := by
      by_contra hn
      simp [weight,hn] at hp
    have hn : (I.U.C (col p)).gain ≠ 0 := by simpa using (I.batch.1.1 (col p)).1
    constructor <;> apply mem_filter.mpr <;> simp [candidates,tag,path,rebase,atNode,hm,hn]
  · intro p
    exact (disjointPathsForBatch_aux_rebase_price I.g (I.U.C (col p))
      (I.disjointPathsForBatch_aux_owns _) (refGain I.R (I.v (col p)))
      I.P.price.val).trans_le (I.batch.1.1 (col p)).2.1.le
  intro j
  rw [sum_pack]
  simpa [tag,weight,← ite_sum_zero] using I.disjointPathsForBatch_aux_full j

abbrev reaches (j : Fin I.J) := (I.J:ℚ) ≤ groupMass I.candidates I.tag I.weight j

def Solution (W : Fin I.J → Walk I.D) :=
  (∀ i, (W i).verts.Nodup) ∧ Pairwise (fun i j ↦ (W i).verts.Disjoint (W j).verts) ∧
    cost W I.costs.val ≤ 2 * (I.J:ℚ) * I.a.val 0 ∧
    ∀ i, ∃ j l, (W i).start ∈ I.first j ∧ (W i).finish ∈ I.last l ∧
      refIndex I.R (row (W i).finish) ≤ refIndex I.R (row (W i).start)

def record := ledger I.weight (conflict I.candidates I.tag)

def available := ∀ j : Fin I.J, ∃ i,
  I.tag i = j ∧ 0 < finalMass I.weight (conflict I.candidates I.tag) i

private theorem disjointPathsForBatch_aux_large (h : ¬ I.available) : ∃ j, I.reaches j := by
  by_contra hn
  exact h (I.disjointPathsForBatch_aux_offers.disjointPathsForBatch_aux_available hn)

def direct (h : I.available) := fun i ↦ I.candidates (pick (h i))

private theorem disjointPathsForBatch_aux_directSolution (h : I.available) : I.Solution (I.direct h) := by
  obtain ⟨he,hn,hs,hc⟩ := I.disjointPathsForBatch_aux_offers.disjointPathsForBatch_aux_direct
    (f := fun i ↦ pick (h i)) (fun i ↦ pick_spec (h i))
  refine ⟨hn,hs,hc,fun i ↦ ⟨i,i,(he i).1,(he i).2,?_⟩⟩
  simp [direct,candidates,path,disjointPathsForBatch_aux_rebase_first,disjointPathsForBatch_aux_rebase_last]

private theorem disjointPathsForBatch_aux_flowSolution {j : Fin I.J} {W : Fin I.J → Walk I.D}
    (h : Paths (later I.first j) (I.last j) W)
    (hc : cost W I.costs.val ≤ 2 * (I.J:ℚ) * I.a.val 0) : I.Solution W := by
  refine ⟨h.simple,h.separate,hc,fun i ↦ ?_⟩
  obtain ⟨l,hl,hs⟩ := (mem_filter.mp (h.first i)).2
  exact ⟨l,j,hs,h.last i,(I.disjointPathsForBatch_aux_ordered hl (mem_filter.mp (h.last i)).2.1
    (mem_filter.mp hs).2.1).le⟩

section
variable {Ω : Type*} {E : Env Ω} {I : Ω → Input}
  (hu : SP E (fun i ↦ (I i).src))
include hu

private theorem disjointPathsForBatch_aux_tableCode : SP E (fun i ↦ .group (I i).g) := by
  have ht : SP E (fun i ↦ .fixedTable (I i).g) := hu.snd.fst.snd.snd.snd.fst
  let g := fun i ↦ (I i).g
  let R := fun i j ↦ (g i).symm (g i j + g i j) = j
  have hex : ∀ i, ∃ j, R i j := fun i ↦ ⟨(g i).symm 0, by simp [R]⟩
  refine (ht.len.selectIndex (R := R) hex ?_).both ht |>.congr ?_
  · intro D l hi
    have row := (ht.pull l).get (i := fun i ↦ i.2) hi
    exact (row.get (i := fun i ↦ i.2) hi).eqFin hi
  · intro u
    have h : R u (pick (hex u)) := pick_spec _
    have h0 : g u (pick (hex u)) = 0 := by simpa [R, Equiv.symm_apply_eq] using h
    have hi : pick (hex u) = (g u).symm 0 := by rw [← h0, Equiv.symm_apply_apply]
    rw [hi]
    rfl

private theorem disjointPathsForBatch_aux_refCode {v : ∀ i, Fin (I i).n} (hv : SP E (fun i ↦ .idx (v i).val)) :
    SP E (fun i ↦ .element (I i).g (refGain (I i).R (v i))) := by
  have hs : SP E (fun i ↦ .indices fun a ↦ ((I i).P.D.tail a).val) := hu.snd.fst.snd.fst.fst
  have hr : SP E (fun i ↦ .pathIds (I i).R.arcs) := hu.snd.snd.snd.fst
  have hi : SP E (fun i ↦ .idx (refIndex (I i).R (v i))) := by
    refine (Run.disjointPathsForBatch_aux_hasRoot hs hr hv).branchOn ?_ ?_
    · intro B f
      refine (Run.disjointPathsForBatch_aux_rootSlot (hs.pull f) (hr.pull f) (hv.pull f) (fun i ↦ i.2)).congr fun i ↦ ?_
      let R := (I i.1).R
      let j := i.2.slot
      have hj : (I i.1).P.D.tail (R.arcs.get j) = v i.1 := pick_spec i.2
      have he := List.get_idxOf R.nodupVerts (j.cast (List.length_map _).symm)
      simp only [List.get_eq_getElem,List.getElem_map,Fin.val_cast] at he hj
      rw [hj] at he
      exact congrArg Value.idx he.symm
    · intro B f
      refine (hr.len.pull f).congr fun i ↦ ?_
      have hn := mt RootedAt.disjointPathsForBatch_aux_iff.mpr i.2
      rw [refIndex,List.idxOf_of_notMem hn,List.length_map]
  exact (disjointPathsForBatch_aux_tableCode hu).pathGain (hr.listTake hi) hu.snd.fst.snd.snd.snd.snd

private theorem disjointPathsForBatch_aux_startsCode : SP E (fun i ↦ .vec (I i).J fun j ↦ .mask ((I i).first j)) := by
  have hq := (disjointPathsForBatch_aux_tableCode hu).snd.len
  have hn := hu.snd.fst.fst
  have hb := hu.snd.snd.snd.snd.fst
  refine hb.len.vec fun _ l hj ↦ ?_
  refine ((hn.mul hq).pull l).mask fun _ r hx ↦ ?_
  have f := r.trans l
  have hv := (hn.pull f).gridRow (hq.pull f) hx
  have hc := (hq.pull f).unpackVertex (hn.pull f) hx
  have hm := (((hb.pull l).get hj).pull r).mem hv
  have hg := disjointPathsForBatch_aux_refCode (hu.pull f) hv
  refine (hm.conj (hc.eqFin hg)).iff fun i ↦ ?_
  simp only [first,mem_filter,mem_univ,true_and,Equiv.eq_symm_apply]
  rfl

private theorem disjointPathsForBatch_aux_endsCode : SP E (fun i ↦ .vec (I i).J fun j ↦ .mask ((I i).last j)) := by
  have hq := (disjointPathsForBatch_aux_tableCode hu).snd.len
  have hn := hu.snd.fst.fst
  have hb := hu.snd.snd.snd.snd.fst
  refine hb.len.vec fun _ l hj ↦ ?_
  refine ((hn.mul hq).pull l).mask fun _ r hx ↦ ?_
  have f := r.trans l
  have hv := (hn.pull f).gridRow (hq.pull f) hx
  have hc := (hq.pull f).unpackVertex (hn.pull f) hx
  have hm := (((hb.pull l).get hj).pull r).mem hv
  have hg := disjointPathsForBatch_aux_refCode (hu.pull f) hv
  refine (hm.conj (hc.eqFin hg).neg).iff fun i ↦ ?_
  simp only [last,mem_filter,mem_univ,true_and,Equiv.eq_symm_apply,ne_eq]
  rfl

private theorem disjointPathsForBatch_aux_pricesCode : SP E (fun i ↦ .fractions (I i).costs) := by
  have hq := (disjointPathsForBatch_aux_tableCode hu).snd.len
  have hp := hu.snd.fst.snd.snd.fst
  exact (Run.disjointPathsForBatch_aux_cyclePrice hq hp.fst).both (Run.disjointPathsForBatch_aux_cyclePrice hq hp.snd)

private theorem disjointPathsForBatch_aux_tailsCode : SP E (fun i ↦ .indices fun a ↦ ((I i).D.tail a).val) :=
  Run.disjointPathsForBatch_aux_cycleSrc (disjointPathsForBatch_aux_tableCode hu) hu.snd.fst.snd.fst.fst

private theorem disjointPathsForBatch_aux_headsCode : SP E (fun i ↦ .indices fun a ↦ ((I i).D.head a).val) :=
  Run.disjointPathsForBatch_aux_cycleDst (disjointPathsForBatch_aux_tableCode hu)
    hu.snd.fst.snd.fst.snd hu.snd.fst.snd.snd.snd.snd

private theorem disjointPathsForBatch_aux_nodesCode : SP E (fun i ↦ .idx ((I i).n*(I i).k)) :=
  hu.snd.fst.fst.mul (disjointPathsForBatch_aux_tableCode hu).snd.len

private theorem disjointPathsForBatch_aux_tagCode : SP E (fun i ↦ .indices fun p ↦ ((I i).tag p).val) := by
  have hj := hu.snd.snd.snd.snd.fst.len
  have ht := hu.snd.snd.snd.snd.snd.snd.len
  exact (hj.mul ht).vec fun _ l hp ↦ (hj.pull l).gridRow (ht.pull l) hp

private theorem disjointPathsForBatch_aux_weightCode : SP E (fun i ↦ .rats (I i).weight) := by
  have hb := hu.snd.snd.snd.snd.fst
  have hv := hu.snd.snd.snd.snd.snd.snd
  have hm := disjointPathsForBatch_aux_fractionValues hu.snd.snd.snd.snd.snd.fst.snd
  refine (hb.len.mul hv.len).vector fun B l hp ↦ ?_
  have hj := (hb.len.pull l).gridRow (hv.len.pull l) hp
  have ha := (hv.len.pull l).unpackVertex (hb.len.pull l) hp
  exact (((hb.pull l).get hj).mem ((hv.pull l).get ha)).iteQ
    ((hm.pull l).entry ha) (Run.zeroQ B)

private theorem disjointPathsForBatch_aux_candidatesCode : SP E (fun i ↦ .disjointPathsForBatch_aux_routes (I i).candidates) := by
  have hj := hu.snd.snd.snd.snd.fst.len
  have hv := hu.snd.snd.snd.snd.snd.snd
  have hl := hu.snd.snd.snd.snd.snd.fst.fst
  refine (hj.mul hv.len).vec fun B l hp ↦ ?_
  have ha := (hv.len.pull l).unpackVertex (hj.pull l) hp
  have hx := (hv.pull l).get ha
  exact Run.disjointPathsForBatch_aux_cycleRebase (C := fun i ↦ (I i.1).U.C (col i.2))
    ((disjointPathsForBatch_aux_tableCode hu).pull l) (hu.snd.fst.snd.fst.fst.pull l)
    (hu.snd.fst.snd.snd.snd.snd.pull l) (disjointPathsForBatch_aux_refCode (hu.pull l) hx)
    ((hl.pull l).get ha) hx (fun i ↦ (I i.1).disjointPathsForBatch_aux_owns (col i.2))

private theorem disjointPathsForBatch_aux_conflictsCode :
    SP E (fun i ↦ .vec ((I i).count*(I i).count) fun p ↦
      .bit (decide (conflict (I i).candidates (I i).tag p))) :=
  disjointPathsForBatch_aux_conflictCode
    (disjointPathsForBatch_aux_nodesCode hu) (disjointPathsForBatch_aux_headsCode hu)
    (disjointPathsForBatch_aux_candidatesCode hu) (disjointPathsForBatch_aux_tagCode hu)

private theorem disjointPathsForBatch_aux_recordCode : SP E (fun i ↦ (I i).record) :=
  disjointPathsForBatch_aux_scanCode (disjointPathsForBatch_aux_weightCode hu)
    (disjointPathsForBatch_aux_conflictsCode hu)
    (fun i ↦ (I i).disjointPathsForBatch_aux_offers.disjointPathsForBatch_aux_valid)

variable (hv : SP E (fun i ↦ (I i).record))
include hv

private theorem disjointPathsForBatch_aux_availableCode :
    SP E (fun i ↦ .bit (decide (I i).available)) := by
  have hg := disjointPathsForBatch_aux_tagCode hu
  have hj := hu.snd.snd.snd.snd.fst.len
  let survives := fun i (j : Fin (I i).J) k ↦ (I i).tag k = j ∧
    0 < finalMass (I i).weight (conflict (I i).candidates (I i).tag) k
  refine (hj.all (R := fun i j ↦ ∃ k, survives i j k) ?_).iff fun _ ↦ Iff.rfl
  intro F f ha
  refine (hg.len.pull f).any (R := fun i k ↦ survives i.1 i.2 k) fun B l hk ↦ ?_
  exact (((hg.pull (l.trans f)).get hk).eqFin (ha.pull l)).conj
    ((Run.zeroQ B).ltQ ((hv.fst.pull (l.trans f)).entry hk))

private theorem disjointPathsForBatch_aux_reachedCode :
    SP E (fun i ↦ .vec (I i).J fun j ↦ .bit (decide ((I i).reaches j))) :=
  disjointPathsForBatch_aux_groupsCode (disjointPathsForBatch_aux_tagCode hu)
    hu.snd.snd.snd.snd.fst.len hv.snd

private theorem disjointPathsForBatch_aux_leftoverCode (h : ∀ i, (I i).available) :
    SP E (fun i ↦ .disjointPathsForBatch_aux_routes ((I i).direct (h i))) :=
  disjointPathsForBatch_aux_directCode (disjointPathsForBatch_aux_tagCode hu)
    hu.snd.snd.snd.snd.fst.len hv.fst h (disjointPathsForBatch_aux_candidatesCode hu)

private theorem disjointPathsForBatch_aux_flowCode (access : Access E) (h : ∀ i, ∃ j, (I i).reaches j) :
    ∃ W : ∀ i, Fin (I i).J → Walk (I i).D, Act E (fun i ↦ .disjointPathsForBatch_aux_routes (W i)) ∧
      ∀ i, (I i).Solution (W i) := by
  have hg := disjointPathsForBatch_aux_reachedCode hu hv
  have hj := hg.len.selectIndex (R := fun i ↦ (I i).reaches) h
    (fun _ f hi ↦ (hg.pull f).get hi)
  have hs := disjointPathsForBatch_aux_laterCode (disjointPathsForBatch_aux_nodesCode hu)
    (disjointPathsForBatch_aux_startsCode hu) hj
  have ht := (disjointPathsForBatch_aux_endsCode hu).get hj
  obtain ⟨W,hw,ok⟩ := disjointPathsForBatch_aux_LP.disjointPathsForBatch_aux_paths
    (r := fun i ↦ 2 * ((I i).J:ℚ) * (I i).a.val 0)
    (disjointPathsForBatch_aux_nodesCode hu) (disjointPathsForBatch_aux_tailsCode hu)
      (disjointPathsForBatch_aux_headsCode hu) (disjointPathsForBatch_aux_pricesCode hu) hs ht hg.len access
    (fun i ↦ (I i).disjointPathsForBatch_aux_offers.nonneg)
      (fun i ↦ (I i).disjointPathsForBatch_aux_offers.disjointPathsForBatch_aux_fractional (pick_spec (h i)))
  exact ⟨W,hw,fun i ↦ (I i).disjointPathsForBatch_aux_flowSolution (ok i).1 (ok i).2⟩

end

/-- Undo the rectangular indexing of vertices and arcs, retaining the
tail group coordinate for each occurrence of an arc. -/
def read {r : ℕ} (u : Fin (r * I.k)) : Fin r × I.G := (row u, I.g (col u))

private theorem disjointPathsForBatch_aux_injective {r : ℕ} : Function.Injective (I.read (r := r)) := by
  intro x y h
  have he : row x = row y := congrArg (@Prod.fst (Fin r) I.G) h
  have hg : col x = col y := I.g.injective (congrArg Prod.snd h)
  exact (pack_rc x).symm.trans (by rw [he,hg,pack_rc])

private theorem disjointPathsForBatch_aux_follow {x y : Node I.n I.k} {l : List (Edge I.e I.k)}
    (h : Follows I.D x l y) :
    Follows (liftGraph I.P.D) (I.read x) (l.map I.read) (I.read y) := by
  induction l generalizing x with
  | nil => obtain rfl : x = y := h; rfl
  | cons a l ih =>
    obtain ⟨rfl,hl⟩ := h
    simpa [read,D,graph,flat,atNode,liftGraph,Follows] using ih hl

def unpack (W : Walk I.D) : Walk (liftGraph I.P.D) :=
  ⟨_,_,_,I.disjointPathsForBatch_aux_follow W.follows⟩

private theorem disjointPathsForBatch_aux_unpackVerts (W : Walk I.D) : (I.unpack W).verts = W.verts.map I.read := by
  simp [unpack,Walk.verts,Function.comp_def,read,D,graph,flat,atNode,liftGraph]

def linkage {W : Fin I.J → Walk I.D} (h : I.Solution W) :
    ArcLinkage (liftGraph I.P.D) I.J where
  path i := ⟨I.unpack (W i),by
    rw [disjointPathsForBatch_aux_unpackVerts]
    exact (h.1 i).map I.disjointPathsForBatch_aux_injective⟩
  disjoint := by
    change Pairwise fun i j ↦ (I.unpack (W i)).verts.Disjoint (I.unpack (W j)).verts
    intro i j hij
    rw [disjointPathsForBatch_aux_unpackVerts,disjointPathsForBatch_aux_unpackVerts,
      List.Disjoint.map_iff I.disjointPathsForBatch_aux_injective]
    exact h.2.1 hij

def accept (out : Value) :=
  ∃ L : ArcLinkage (liftGraph I.P.D) I.J,
    out = liftedPathOutput I.g L ∧
    (∑ i, ((L.path i).arcs.map fun a ↦ I.P.price.val a.1).sum) ≤
      2 * (I.J : ℚ) * I.a.val 0 ∧
    ∀ i, let u := (L.path i).start
         let v := (L.path i).finish
         (∃ j, u.1 ∈ I.B j) ∧ (∃ j, v.1 ∈ I.B j) ∧ refIndex I.R v.1 ≤ refIndex I.R u.1 ∧
         u.2 = refGain I.R u.1 ∧ v.2 ≠ refGain I.R v.1

private theorem disjointPathsForBatch_aux_correct {W : Fin I.J → Walk I.D} (h : I.Solution W) :
    I.accept (liftedPathOutput I.g (I.linkage h)) := by
  refine ⟨_,rfl,?_,fun i ↦ ?_⟩
  · simp only [linkage,unpack,List.map_map]
    exact h.2.2.1
  obtain ⟨j,l,hs,ht,hi⟩ := h.2.2.2 i
  obtain ⟨hm,hg⟩ := (mem_filter.mp hs).2
  obtain ⟨hm',hg'⟩ := (mem_filter.mp ht).2
  exact ⟨⟨_,hm⟩,⟨_,hm'⟩,hi,hg,hg'⟩

section
variable {Ω : Type*} {E : Env Ω} {I : Ω → Input} {W : ∀ i, Fin (I i).J → Walk (I i).D}

private theorem disjointPathsForBatch_aux_outputCode (hu : SP E (fun i ↦ (I i).src))
    (hw : SP E (fun i ↦ .disjointPathsForBatch_aux_routes (W i)))
    (h : ∀ i, (I i).Solution (W i)) :
    SP E (fun i ↦ liftedPathOutput (I i).g ((I i).linkage (h i))) := by
  have he := hu.snd.fst.snd.fst.fst.len
  have hk := (disjointPathsForBatch_aux_tableCode hu).snd.len
  refine hw.len.vec fun B f hj ↦ ?_
  have hl := ((hw.pull f).get (i := fun i ↦ i.2) hj).snd.snd
  refine hl.listMap
    (d := fun (i : Steps fun i ↦ (I i).J) (a : Fin (I i.1).e × (I i.1).G) ↦ .pair (.idx a.1.val) (.groupIndex (I i.1).g a.2))
    (f := fun (i : Steps fun i ↦ (I i).J) ↦ (I i.1).read (r := (I i.1).e)) ?_
  intro C l ha
  have hn := he.pull (l.trans f)
  have hq := hk.pull (l.trans f)
  refine ((hn.gridRow hq ha).both (hq.unpackVertex hn ha)).congr fun i ↦ ?_
  simp [read,Value.groupIndex,Graphic.Grid.col]

private theorem disjointPathsForBatch_aux_access (silent : ∀ i, E.oracle i = GroupSFM.Machine.silent)
    (src : E.src = fun i ↦ .pair (I i).src (I i).record) : Access E := by
  have h : Act E (fun i ↦ .pair (I i).src (I i).record) := Act.arg E src
  exact ⟨silent,src.symm ▸ h,fun i ↦ (I i).a,h.fst.snd.snd.fst⟩

private theorem disjointPathsForBatch_aux_finish (hu : SP E (fun i ↦ (I i).src)) (ha : Access E)
    (hw : Act E (fun i ↦ .disjointPathsForBatch_aux_routes (W i))) (h : ∀ i, (I i).Solution (W i)) :
    ∃ out, Act E out ∧ ∀ i, (I i).accept (out i) := by
  refine ⟨_,ha.disjointPathsForBatch_aux_post hw
    (fun B f hv ↦ disjointPathsForBatch_aux_outputCode (hu.pull f) hv h),
    fun i ↦ (I i).disjointPathsForBatch_aux_correct (h i)⟩

end

/-- Count input words, including all arc occurrences in all the listed cycles. -/
def size := I.n + I.e + I.U.count + I.m + I.κ

section
variable {Ω : Type*} {N : Ω → ℕ}

private theorem disjointPathsForBatch_aux_idxWords {j : Ω → ℕ} (h : Time N j) :
    Time N (fun i ↦ (Value.idx (j i)).words) := h.add (.const 1)

private theorem disjointPathsForBatch_aux_cycleWords {I : Ω → Input} {C : ∀ i, SimpleCycle (I i).P.D}
    (hn : Time N (fun i ↦ (I i).n)) (he : Time N (fun i ↦ (I i).e)) :
    Time N (fun i ↦ (Value.ofList (fun j ↦ .idx j.val) (C i).arcs).words) := by
  apply WordCost.vec
  · exact hn.mono fun i ↦ by simpa using (C i).nodupVerts.length_le_card
  exact WordCost.index (he.pull Sigma.fst)

end

private theorem disjointPathsForBatch_aux_words : Time size (fun i ↦ i.src.words) := by
  have hn : Time size n := Small.base.mono fun i ↦ by unfold size; omega
  have he : Time size e := Small.base.mono fun i ↦ by unfold size; omega
  have ht : Time size (fun i ↦ i.U.count) := Small.base.mono fun i ↦ by unfold size; omega
  have hm : Time size m := Small.base.mono fun i ↦ by unfold size; omega
  have hd : Time size κ := Small.base.mono fun i ↦ by unfold size; omega
  have hk : Time size k := hm.mono fun i ↦ i.hk
  have hj : Time size J := (hm.mul hd).add (.const 1)
  have graph : Time size (fun i ↦ (Value.pricedGraph i.g i.P).words) := by
    refine WordCost.pair (disjointPathsForBatch_aux_idxWords hn)
      (WordCost.pair (WordCost.pair ?_ ?_)
        (WordCost.pair (WordCost.fractions he)
          (WordCost.pair ?_ ?_)))
    · exact WordCost.vec he (WordCost.index (hn.pull Sigma.fst))
    · exact WordCost.vec he (WordCost.index (hn.pull Sigma.fst))
    · exact WordCost.vec hk
        (WordCost.vec (hk.pull Sigma.fst)
          (WordCost.index ((hk.pull Sigma.fst).pull Sigma.fst)))
    exact WordCost.vec he (WordCost.index (hk.pull Sigma.fst))
  refine WordCost.pair
    (WordCost.pair (disjointPathsForBatch_aux_idxWords hm)
      (disjointPathsForBatch_aux_idxWords hd))
    (WordCost.pair graph
      (WordCost.pair (WordCost.fractions (.const 1))
        (WordCost.pair (disjointPathsForBatch_aux_cycleWords hn he)
          (WordCost.pair ?_
            (WordCost.pair (WordCost.pair ?_
              (WordCost.fractions ht)) ?_)))))
  · apply WordCost.vec hj
    simp only [Value.mask_words]
    exact ((hn.add hn).add (.const 1)).pull Sigma.fst
  · exact WordCost.vec ht
      (disjointPathsForBatch_aux_cycleWords (I := Sigma.fst) (hn.pull Sigma.fst) (he.pull Sigma.fst))
  exact WordCost.vec ht (WordCost.index (hn.pull Sigma.fst))

def env := make size src disjointPathsForBatch_aux_words

private theorem disjointPathsForBatch_aux_program : ∃ q d e, ∀ i : Input, Runs q d e i.size i.src i.accept := by
  have hu : SP env src := Run.arg _
  have hs : Act env src := Act.arg env rfl
  have ha : Access env := ⟨fun _ ↦ rfl,hs,a,hs.snd.snd.fst⟩
  obtain ⟨_,prep⟩ := ha.disjointPathsForBatch_aux_start
    (hu.both (disjointPathsForBatch_aux_recordCode (I := id) hu))
  let X : Env Input := ⟨env.oracle,env.N,fun i ↦ .pair i.src i.record,env.pre,prep.out.1,prep.out.2⟩
  let C := fun i : Input ↦ ¬ i.available
  have hv : SP X (fun i ↦ .pair i.src i.record) := Run.arg _
  have ax := disjointPathsForBatch_aux_access (I := id) (E := X) (fun _ ↦ rfl) rfl
  have test : SP X (fun i ↦ .bit (decide (C i))) :=
    (disjointPathsForBatch_aux_availableCode (I := id) hv.fst hv.snd).neg
  obtain ⟨_,check⟩ := ax.disjointPathsForBatch_aux_start test
  let F := X.on C
  let B := X.on (fun i ↦ ¬ C i)
  have hf : SP F (fun i ↦ .pair i.val.src i.val.record) := Run.arg _
  have hb : SP B (fun i ↦ .pair i.val.src i.val.record) := Run.arg _
  have af := disjointPathsForBatch_aux_access (I := @Subtype.val _ C) (E := F) (fun _ ↦ rfl) rfl
  have ab := disjointPathsForBatch_aux_access (I := @Subtype.val _ fun i ↦ ¬ C i) (E := B) (fun _ ↦ rfl) rfl
  obtain ⟨W,hw,ok⟩ := disjointPathsForBatch_aux_flowCode hf.fst hf.snd af
    (fun i ↦ i.val.disjointPathsForBatch_aux_large i.property)
  obtain ⟨y,hy,ey⟩ := disjointPathsForBatch_aux_finish hf.fst af hw ok
  have avail (i : {i // ¬ C i}) : i.val.available := not_not.mp i.property
  obtain ⟨z,hz,ez⟩ := disjointPathsForBatch_aux_finish hb.fst ab
    (ab.disjointPathsForBatch_aux_start (disjointPathsForBatch_aux_leftoverCode hb.fst hb.snd avail))
    (fun i ↦ i.val.disjointPathsForBatch_aux_directSolution (avail i))
  let out := fun i ↦ if h : C i then y ⟨i,h⟩ else z ⟨i,h⟩
  have alg : Act X out := by
    apply Seed.Integral.split (C := C) (E := X) check
    · have eq : (fun u : {i // C i} ↦ out u.val) = y := by
        funext u
        exact dite_eq_left u.property
      rw [eq]
      exact hy
    · have eq : (fun u : {i // ¬ C i} ↦ out u.val) = z := by
        funext u
        exact dite_eq_right u.property
      rw [eq]
      exact hz
  obtain ⟨_,tail⟩ := alg
  have done : Act env out := ⟨_,prep.comp tail⟩
  apply Act.finish (accept := accept) done
  intro i
  unfold out
  split
  · exact ey ⟨i,by assumption⟩
  exact ez ⟨i,by assumption⟩

/-- Absorb the two unary parameters into the degree of the polynomial. -/
def degree (d : ℕ) (p : ℕ × ℕ) := (p.1 + p.2 + 1) * d

private theorem disjointPathsForBatch_aux_computable_degree (d : ℕ) : Computable (degree d) :=
  (Primrec.nat_mul.comp (Primrec.nat_add.comp
    (Primrec.nat_add.comp Primrec.fst Primrec.snd) (Primrec.const 1)) (Primrec.const d)).to_comp

private theorem disjointPathsForBatch_aux_absorb (s m κ d : ℕ) :
    (s + m + κ + 2)^d ≤ (s + 2)^degree d (m,κ) := by
  unfold degree
  rw [pow_mul,pow_succ]
  apply Nat.pow_le_pow_left
  have h : m+κ+1 ≤ (s+2)^(m+κ) :=
    le_trans (Nat.lt_two_pow_self (n := m+κ)) (Nat.pow_le_pow_left (by omega) _)
  dsimp only
  nlinarith

end Input
end disjointPathsForBatch_aux_Batch

open disjointPathsForBatch_aux_Batch in
/-- Claim F.A (Disjoint paths for a batch). In the proof of Lemma 8.2, given the quotient
graph, weighted cycle list, assigned vertices, reference cycle and selected batch intervals,
find J disjoint lifted paths of total cost at most 2Ja. Each ends no later than its start
on the batch. -/
theorem disjointPathsForBatch :
    ∃ (q : ICode) (time bits : ℕ × ℕ → ℕ), Computable time ∧ Computable bits ∧
    ∀ m κ : ℕ, 2 ≤ m → Wall.PackingGainsAfterDeletion.{0,0,0} m κ →
      let d := time (m,κ)
      let b := bits (m,κ)
      ∀ (Γ : Type) [AddCommGroup Γ] {n e k : ℕ} (g : Fin k ≃ Γ) (P : PricedGraph Γ n e)
        (R : SimpleCycle P.D) (a : Fractions 1) B U v, k ≤ m → 0 ≤ P.price.val → 0 < a.val 0 →
        Batch P R (a.val 0) m κ B U v →
        let data := batchInput (m := m) (κ := κ) g P R a B U v
        Runs q d b (n+e+U.count) (packingInput m κ data) fun out ↦
          ∃ L : ArcLinkage (liftGraph P.D) (batchSize m κ),
            out = liftedPathOutput g L ∧
            (∑ i, ((L.path i).arcs.map fun a ↦ P.price.val a.1).sum) ≤
              2 * (batchSize m κ : ℚ) * a.val 0 ∧
            ∀ i, let u := (L.path i).start
                 let v := (L.path i).finish
                 (∃ j, u.1 ∈ B j) ∧ (∃ j, v.1 ∈ B j) ∧ refIndex R v.1 ≤ refIndex R u.1 ∧
                 u.2 = refGain R u.1 ∧ v.2 ≠ refGain R v.1 := by
  obtain ⟨q,d,b,h⟩ := Input.disjointPathsForBatch_aux_program
  refine ⟨q,Input.degree d,Input.degree b,
    Input.disjointPathsForBatch_aux_computable_degree _,Input.disjointPathsForBatch_aux_computable_degree _,?_⟩
  intro m κ _ _
  dsimp only
  intro Γ _ n e k g P R a B U v hk nn pos batch
  let I : Input := ⟨m,κ,n,e,k,Γ,g,P,R,a,B,U,v,hk,nn,pos,batch⟩
  obtain ⟨t,out,run,calls,time,bits,ok⟩ := h I
  refine ⟨t,out,run,calls,?_,?_,ok⟩
  · exact time.trans (Nat.mul_le_mul_left 1 (Input.disjointPathsForBatch_aux_absorb (n+e+U.count) m κ d))
  apply bits.trans
  apply Nat.mul_le_mul_left
  have eq : I.size + I.src.width + 2 = (n+e+U.count + I.src.width) + m + κ + 2 := by
    change n+e+U.count+m+κ+I.src.width+2 = _
    omega
  rw [eq]
  exact Input.disjointPathsForBatch_aux_absorb _ m κ b

/-- Claim F.B. Read an opened cycle from left to right. If the next arc would
exceed δ, discard it and start the next piece empty. In particular this removes
all extra arcs of length one. The initial piece is empty as well. -/
def cutPieces {f : ℕ} (w : Vec ℚ f) (piece : List (Fin f)) :
    List (Fin f) → List (List (Fin f))
  | [] => [piece]
  | i :: rest =>
    if (piece.map w).sum + w i ≤ δ then cutPieces w (piece ++ [i]) rest
    else piece :: cutPieces w [] rest

namespace PieceCover

variable {f : ℕ} {A : NetworkOpt.Digraph Unit n f} {w : Vec ℚ f}
    {D : NetworkOpt.Digraph Unit n e} {d : Vec ℚ e}

private theorem route {x y : Fin n} {t : ℚ} (h : Balls.Reach D d x y t) :
    NearBy D d x y t := by
  obtain ⟨_, l, hl, ht, _⟩ := h
  exact ⟨⟨x,y,l,hl⟩,rfl,rfl,ht⟩

private theorem pieces (fit : Fits D d A w) (hd : 0 ≤ d)
    (l acc : List (Fin f)) (u v z : Fin n)
    (ha : Follows A u acc v) (hc : (acc.map w).sum ≤ δ) (hl : Follows A v l z)
    (p : List (Fin f)) (hp : p ∈ cutPieces w acc l) :
    ∃ x y, Balls.Piece D d A w x p y := by
  have good (xs : List (Fin f)) : Balls.Fitted D d A w xs := by
    intro a _
    rcases fit a with h | ⟨i,h₁,h₂,h₃⟩
    · rw [h]
      norm_num [Balls.δ]
    · rw [h₃]
      exact ⟨hd i, fun _ ↦ ⟨i,h₁.symm,h₂.symm,le_rfl⟩⟩
  induction l generalizing acc u v with
  | nil =>
    rw [cutPieces,List.mem_singleton] at hp
    subst p
    exact ⟨u,v,good _,ha,hc⟩
  | cons a l ih =>
    rw [cutPieces] at hp
    split at hp
    · rename_i h
      refine ih (acc ++ [a]) u (A.head a) ((follows_append ..).mpr ⟨v,ha,hl.1,rfl⟩)
        (by simpa using h) hl.2 hp
    · rcases List.mem_cons.mp hp with rfl | hp
      · exact ⟨u,v,good _,ha,hc⟩
      · exact ih [] _ (A.head a) rfl (by norm_num [δ]) hl.2 hp

private def centers (p : Fin n × Fin n) : BallPair n :=
  ⟨p.1, p.2, ⟨fun _ ↦ 1, fun _ ↦ 16, fun _ ↦ by decide⟩⟩

private theorem member {p : Fin n × Fin n} {x : Fin n} (h : Balls.Inside D d p x) (b : Bool) :
    x ∈ balls D d (centers p) b := by
  cases b
  · exact route h.2
  · exact route h.1

theorem cover {m : ℕ} {I : Set (Set (Fin n))} (few : FewDisjoint m I)
    (fit : Fits D d A w) (hd : 0 ≤ d) (C : SimpleCycle A) (p : List (Fin f))
    (hp : p ∈ cutPieces w [] C.arcs) :
    ∃ ps : List (BallPair n), ps.length ≤ 2*m ∧
      (∀ q ∈ ps, GoodPair D d I q ∧ q.plus = δ ∧ q.minus = δ) ∧
      exceptions D d ps (p.map fun i ↦ ⟨A.tail i, A.head i, w i⟩) ≤ 2*m := by
  obtain ⟨u,v,hp'⟩ := pieces fit hd C.arcs [] C.start C.start C.finish rfl
    (by norm_num [δ]) C.follows p hp
  let B : Set (Finset (Fin n)) := {S | ↑S ∈ I}
  have bound : Balls.PackingBound B m := by
    intro t f hf hdis
    by_contra! h
    apply few
    refine ⟨fun i ↦ ↑(f (i.castLE h)),fun i ↦ ⟨(hf _).2,?_⟩,?_⟩
    · exact Finset.coe_nonempty.mpr (hf _).1
    · intro i j hne
      exact Finset.disjoint_coe.mpr (hdis (Fin.castLE_injective h |>.ne hne))
  obtain ⟨ps,H⟩ := hp'.byReturns bound
  refine ⟨ps.map centers, by simpa using H.size, ?_, ?_⟩
  · intro q hq
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hq
    obtain ⟨near,ok⟩ := H.good a ha
    refine ⟨⟨route near,?_⟩,rfl,rfl⟩
    rcases ok with back | h
    · exact Or.inl (route back)
    right
    have he : largeIntersection D d (centers a) = ↑(Balls.area D d a.1 a.2) := by
      ext x
      rw [Finset.mem_coe,Balls.mem_area]
      have eq (y z : Fin n) (t : ℚ) : NearBy D d y z t ↔ Balls.Reach D d y z t := by
        refine ⟨?_,route⟩
        rintro ⟨⟨y,z,xs,hf⟩,rfl,rfl,ht⟩
        exact ⟨_,xs,hf,ht,rfl⟩
      exact and_congr (eq _ _ _) (eq _ _ _)
    rw [he]
    exact h
  · unfold exceptions
    rw [List.filter_map,List.length_map]
    refine le_trans ?_ H.loss
    have mono {b c : Fin f → Bool} (h : ∀ i, b i → c i) (l : List (Fin f)) :
        (l.filter b).length ≤ (l.filter c).length := by
      induction l with
      | nil => exact le_rfl
      | cons i l ih =>
        have := h i
        cases hb : b i <;> cases hc : c i <;> simp_all
        omega
    unfold Balls.num
    apply mono
    intro a
    simp only [Function.comp_apply, decide_eq_true_eq]
    intro h
    rintro ⟨ha,q,hq,hx,hy⟩
    exact h ⟨ha,centers q,List.mem_map_of_mem hq,fun b ↦ ⟨member hx b,member hy b⟩⟩

end PieceCover

/-- Claim F.B (Covering one piece). Under the hypotheses of Lemma 9.5 open each given
simple cycle at its start. On each resulting piece, at most 2m pairs satisfying (i)
cover all but at most 2m occurrences as in (ii), with both radii δ. Fits identifies
each surviving arc with an original arc of the same endpoints and length. -/
theorem coveringOnePiece :
    ∀ (m n e : ℕ) (Θ : ℚ) (D : NetworkOpt.Digraph Unit n e) (d : Vec ℚ e) I,
      1 ≤ m → 0 ≤ Θ → 0 ≤ d → FewDisjoint (n := n) m I →
      ∀ (f : ℕ) (A : NetworkOpt.Digraph Unit n f) (w : Vec ℚ f) (cs : List (SimpleCycle A)),
        Fits D d A w → cs.length ≤ m → ((cs.flatMap fun C ↦ C.arcs).map w).sum ≤ Θ →
        ∀ C ∈ cs, ∀ piece ∈ cutPieces w [] C.arcs,
          ∃ ps : List (BallPair n), ps.length ≤ 2*m ∧
            (∀ p ∈ ps, GoodPair D d I p ∧ p.plus = δ ∧ p.minus = δ) ∧
            exceptions D d ps (piece.map fun i ↦ ⟨A.tail i, A.head i, w i⟩) ≤ 2*m := by
  intro m n e Θ D d I _ _ hd hf f A w cs fit _ _ C _ p hp
  exact PieceCover.cover hf fit hd C p hp

end GroupOptimization.GroupConstrainedIP
