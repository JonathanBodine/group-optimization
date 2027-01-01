import GeneralDeltaIP.AstraTree.Leaf

/-! # Computing a table with small inputs without knowing B or a root -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Astra.Shore.Box

open Matrix Polyhedra IP GroupConstrainedIP GroupSFM GroupSFM.Machine
open scoped Classical

open Paper.S1 Paper.S6.Slice Binary GroupConstrainedIP.Certificates TrimodularIP.Program

variable {J : Box} {S : J.Side}

open Finset

/-- A finite collection of input slots and joins. In the application,
a join is the message across an oriented edge or a possible root.
The order of the slots carries no bound on message sizes. -/
structure Plan (n : ℕ) where
  t : ℕ
  set : Fin t → Mask n
  tip : Finset (Fin t)
  a : Fin t → Fin t
  b : Fin t → Fin t
  c : Fin t → Fin t
  valid : ∀ i ∉ tip, Partition (set i) (set (a i)) (set (b i)) (set (c i))

variable {D k W B g : ℕ}

namespace Plan

variable (P : Plan J.N)

abbrev Slot {n : ℕ} (A : Plan n) := Fin A.t

def cheap (W B : ℕ) (i : P.Slot) :=
  i ∈ P.tip ∨ Count J.I.space J.I.a.val (P.set i) W B

def Goal (A : Finset P.Slot) := ∃ i, i ∈ A ∧ P.set i = univ

def Ready (A : Finset P.Slot) (i : P.Slot) :=
  i ∉ A ∧ P.a i ∈ A ∧ P.b i ∈ A ∧ P.c i ∈ A

/-- A witness for the time analysis only. On every unfinished set of
computed slots there is a legal join whose three inputs are cheap. -/
def Progress (W B : ℕ) := ∀ A, P.tip ⊆ A → ¬ P.Goal A →
  ∃ i, P.Ready A i ∧ P.cheap (J := J) W B (P.a i) ∧
    P.cheap (J := J) W B (P.b i) ∧ P.cheap (J := J) W B (P.c i)

structure Valid (D k g W B : ℕ) : Prop where
  pos : 1 ≤ D
  size : J.I.L.m ≤ g
  width : Width univ J.l J.u W
  leaves : ∀ i ∈ P.tip, J.Leaf (P.set i) D k
  progress : P.Progress (J := J) W B

def limit (n D k g W B : ℕ) := g * ((alphabet n D W)^k + B)
def bound (n D k g W B : ℕ) := (3 * limit n D k g W B + 1)^3

structure State where
  active : Finset P.Slot
  table : P.Slot → J.Table

variable {P}

namespace State

variable (s : State (J := J) P)

def cost (i : P.Slot) :=
  (s.table (P.a i)).len + (s.table (P.b i)).len + (s.table (P.c i)).len

def pickable (i) := ¬ P.Goal s.active ∧ P.Ready s.active i ∧
  ∀ j, P.Ready s.active j → s.cost i ≤ s.cost j

def append (i : P.Slot) : State (J := J) P where
  active := insert i s.active
  table := fun j ↦ if j = i then (cross (P.set i) (s.table (P.a i)) (s.table (P.b i))
    (s.table (P.c i))).table else s.table j

def next := if h : ∃ i, s.pickable i then s.append (Machine.pick h) else s

def state : ℕ → State (J := J) P
  | 0 => s
  | r+1 => (state r).next

structure Inv (D k g W B r : ℕ) : Prop where
  tips : P.tip ⊆ s.active
  good : ∀ i ∈ s.active, J.Good (P.set i) (s.table i)
  wait : ∀ i ∉ s.active, (s.table i).len = 0
  rooms : ∀ i, (s.table i).len ≤ bound J.N D k g W B
  step : r ≤ s.active.card ∨ P.Goal s.active

end State

variable {n r : ℕ}

theorem leaf_count (pos : 1 ≤ D) (l : J.Leaf S D k) (W : ℕ) :
    Count J.I.space J.I.a.val S W ((alphabet J.N D W)^k) := by
  obtain ⟨_,_,_,solve⟩ := Chart.smallBases D pos
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,p,_,sm,_⟩ := solve _ _ (h_small l)
  exact (counting _ _ _ W D _ sm (detects_basis p)).1.mono (Nat.pow_le_pow_right (by omega) l.2)

theorem Valid.local_width (v : P.Valid (J := J) D k g W B) (i) :
    Width (P.set i) J.l J.u W := fun j _ ↦ v.width j (mem_univ _)

theorem Valid.small (v : P.Valid (J := J) D k g W B) {i} (h : P.cheap (J := J) W B i)
    {T} (t : J.Good (P.set i) T) : T.len ≤ limit J.N D k g W B := by
  refine t.size (v.local_width i) ?_ v.size
  rcases h with e|e
  · exact (leaf_count v.pos (v.leaves i e) W).mono (Nat.le_add_right _ _)
  exact e.mono (Nat.le_add_left _ _)

theorem bound_le (n D k g W B : ℕ) : limit n D k g W B ≤ bound n D k g W B := by
  unfold bound
  exact le_trans (show limit n D k g W B ≤ 3 * limit n D k g W B + 1 by omega)
    (Nat.le_self_pow (by decide : (3 : ℕ) ≠ 0) _)

namespace State

variable {s : State (J := J) P}

theorem first (v : P.Valid (J := J) D k g W B) (e : s.active = P.tip)
    (h : ∀ i ∈ P.tip, J.Good (P.set i) (s.table i))
    (w : ∀ i ∉ P.tip, (s.table i).len = 0) : s.Inv D k g W B 0 := by
  refine ⟨e.ge,by rw [e]; exact h,by rw [e]; exact w,fun i ↦ ?_,Or.inl (Nat.zero_le _)⟩
  by_cases hi : i ∈ P.tip
  · exact (v.small (Or.inl hi) (h i hi)).trans (bound_le ..)
  rw [w i hi]
  exact Nat.zero_le _

theorem exists_pick (v : P.Valid (J := J) D k g W B) (u : s.Inv D k g W B r)
    (h : ¬ P.Goal s.active) : ∃ i, s.pickable i := by
  obtain ⟨i,hi,_⟩ := v.progress _ u.tips h
  let A := univ.filter (P.Ready s.active)
  obtain ⟨j,hj,min⟩ := exists_min_image A s.cost ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩⟩
  exact ⟨j,h,(mem_filter.mp hj).2,fun j hj ↦ min _ (mem_filter.mpr ⟨mem_univ _,hj⟩)⟩

theorem append_ok (v : P.Valid (J := J) D k g W B) (u : s.Inv D k g W B r)
    {i} (h : s.pickable i) : (s.append i).Inv D k g W B (r+1) := by
  obtain ⟨no,⟨ni,ha,hb,hc⟩,least⟩ := h
  have ready := cross_ok (P.valid i (fun he ↦ ni (u.tips he)))
    (u.good _ ha) (u.good _ hb) (u.good _ hc)
  refine ⟨u.tips.trans (subset_insert ..),?_,?_,?_,Or.inl ?_⟩
  · intro j hj
    rcases mem_insert.mp hj with rfl|hj
    · simp only [append, if_true]; exact ready
    by_cases e : j = i
    · subst j; exact (ni hj).elim
    simpa [append,e] using u.good j hj
  · intro j hj
    obtain ⟨e,f⟩ := not_or.mp (mt mem_insert.mpr hj)
    simp [append,e,u.wait j f]
  · intro j
    by_cases e : j = i
    · subst j
      obtain ⟨z,hz,a,b,c⟩ := v.progress _ u.tips no
      have boundCost := (least z hz).trans (add_le_add
        (add_le_add (v.small a (u.good _ hz.2.1)) (v.small b (u.good _ hz.2.2.1)))
        (v.small c (u.good _ hz.2.2.2)))
      unfold cost at boundCost
      simp only [append, if_true, bound, pow_succ, pow_zero, one_mul]
      refine le_trans (Pool.size _) ?_
      change (s.table _).len * (s.table _).len * (s.table _).len ≤ _
      exact Nat.mul_le_mul (Nat.mul_le_mul (by omega) (by omega)) (by omega)
    simpa [append,e] using u.rooms j
  · simp only [append, card_insert_of_notMem ni]
    exact Nat.succ_le_succ (u.step.resolve_right no)

theorem later (v : P.Valid (J := J) D k g W B) (u : s.Inv D k g W B r) :
    s.next.Inv D k g W B (r+1) := by
  unfold next
  split_ifs with h
  · exact append_ok v u (Machine.pick_spec h)
  exact ⟨u.tips,u.good,u.wait,u.rooms,Or.inr (by_contra fun e ↦ h (exists_pick v u e))⟩

theorem always (v : P.Valid (J := J) D k g W B) (u : s.Inv D k g W B 0) (t : ℕ) :
    (s.state t).Inv D k g W B t := by
  induction t with
  | zero => exact u
  | succ t ih => exact later v ih

theorem done (v : P.Valid (J := J) D k g W B) (u : s.Inv D k g W B P.t) :
    P.Goal s.active := by
  by_contra h
  obtain ⟨i,e,_⟩ := v.progress _ u.tips h
  have l := card_finset_fin_le (insert i s.active)
  rw [card_insert_of_notMem e.1] at l
  exact Nat.not_succ_le_self _ (l.trans (u.step.resolve_right h))

end State

end Plan

end GroupOptimization.GeneralDeltaIP.Astra.Shore.Box
