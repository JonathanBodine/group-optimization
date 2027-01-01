import GeneralDeltaIP.Paper2.BareissColumns

/-! # Dense column-operation costs

The current row has a separate bit bound b. Throughout its Euclidean
sweep all quotients are at most 2^b in magnitude, even if other rows
and the accumulating unimodular matrix have grown larger.
-/

namespace GroupOptimization.GeneralDeltaIP.Paper.S2.Bareiss.Completion

variable {r n b s t u : ℕ} {S : State r n} {p j : Fin n}

def work (n b : ℕ) := 128*(n+1)^2 + b + 64
def updateWork (n b : ℕ) := 128*(n+1)^2 + b + 1

theorem work_min (n b : ℕ) : 64 ≤ work n b := by unfold work; omega

theorem pow_mono {s t : ℕ} (h : s ≤ t) : (2:ℕ)^s ≤ 2^t := Nat.pow_le_pow_right (by decide) h

def RowBound (v : Fin n → ℤ) (s : ℕ) : Prop := ∀ k, (v k).natAbs ≤ 2^s

structure Small (S : State r n) (s : ℕ) : Prop where
  data : Fits S.A (2^s)
  acc : Fits S.U (2^s)

theorem Small.mono (a : Small S s) (h : s ≤ t) : Small S t :=
  ⟨a.data.mono (pow_mono h),a.acc.mono (pow_mono h)⟩

/-- Overestimating bit growth by the work allowance simplifies composition. -/
structure Advance (a : Run (State r n)) (s t : ℕ) : Prop where
  cost : a.Within t (2^(s+t))
  small : Small a.val (s+t)

theorem Advance.mono {a : Run (State r n)} (h : Advance a s t) (le : t ≤ u) :
    Advance a s u :=
  ⟨h.cost.mono le (pow_mono (by omega)),h.small.mono (by omega)⟩

theorem Advance.seq {a c : Run (State r n)} (h : Advance a s t) (k : Advance c (s+t) u) :
    Advance (a.seq c) s (t+u) :=
  ⟨((h.cost.space (pow_mono (by omega))).seq (k.cost.space (pow_mono (by omega)))),
    k.small.mono (by omega)⟩

theorem Advance.pre {α : Type} {a : Run (State r n)} {z : Run α}
    (h : Advance a s t) (c : z.Within u (2^s)) : Advance (z.seq a) s (u+t) :=
  ⟨(c.space (pow_mono (by omega))).seq (h.cost.space (pow_mono (by omega))),
    h.small.mono (by omega)⟩

theorem Advance.skip (w : ℕ) (h : Small S s) : Advance (Run.control w S) s w :=
  ⟨Run.control_cost _ _,h.mono (by omega)⟩

def EntryCost (op : Op n) (s b : ℕ) : Prop :=
  ∀ v, RowBound v s → ∀ k, (op v k).Within 24 (2^(s+b+1)) ∧
    (op v k).val.natAbs ≤ 2^(s+b+1)

theorem unchanged {x : ℤ} (b : ℕ) (h : x.natAbs ≤ 2^s) :
    x.natAbs ≤ 2^(s+b+1) := h.trans (pow_mono (by omega))

theorem negate_cost (p : Fin n) (s b : ℕ) : EntryCost (negate 0 p) s b := by
  intro v hv k
  have le := unchanged b (hv p)
  have neg : (0 - v p).natAbs ≤ 2^(s+b+1) := by simpa using le
  by_cases e : k = p
  · subst k
    simp only [negate]
    exact ⟨((Run.control_cost 2 ()).seq (Run.sub_cost (by simp) le neg)).time (by decide),neg⟩
  simp only [negate,ite_eq_right e]
  have x := unchanged b (hv k)
  exact ⟨((Run.control_cost 2 ()).seq (Run.load_cost x)).time (by decide),x⟩

theorem mulSub_cost {x y c : ℤ} (hx : x.natAbs ≤ 2^s) (hy : y.natAbs ≤ 2^s)
    (hc : c.natAbs ≤ 2^b) :
    ((Run.mul y c).seq (Run.sub x (y*c))).Within 16 (2^(s+b+1)) ∧
    (x-y*c).natAbs ≤ 2^(s+b+1) := by
  have prod : (y*c).natAbs ≤ 2^(s+b) := by
    rw [Int.natAbs_mul,pow_add]
    exact Nat.mul_le_mul hy hc
  have a := hx.trans (pow_mono (show s ≤ s+b by omega))
  have d : (x-y*c).natAbs ≤ 2^(s+b+1) :=
    (Int.natAbs_sub_le _ _).trans (by rw [pow_succ]; omega)
  have l := prod.trans (pow_mono (show s+b ≤ s+b+1 by omega))
  exact ⟨(Run.mul_cost (unchanged b hy) (hc.trans (pow_mono (by omega))) l).seq
    (Run.sub_cost (unchanged b hx) l d),d⟩

theorem exchange_cost (p j : Fin n) {q : ℤ} (hq : q.natAbs ≤ 2^b) (s : ℕ) :
    EntryCost (exchange p j q) s b := by
  intro v hv k
  by_cases e : k = p
  · simp only [exchange,ite_eq_left e]
    have x := unchanged b (hv j)
    exact ⟨((Run.control_cost 4 ()).seq (Run.load_cost x)).time (by decide),x⟩
  simp only [exchange,ite_eq_right e]
  by_cases d : k = j
  · rw [ite_eq_left d]
    obtain ⟨a,c⟩ := mulSub_cost (hv p) (hv j) hq
    exact ⟨((Run.control_cost 4 ()).seq a).time (by decide),c⟩
  rw [ite_eq_right d]
  have x := unchanged b (hv k)
  exact ⟨((Run.control_cost 4 ()).seq (Run.load_cost x)).time (by decide),x⟩

theorem shear_cost (p : Fin n) {c : Fin n → ℤ} (hc : RowBound c b) (s : ℕ) :
    EntryCost (shear p c) s b := by
  intro v hv k
  by_cases e : k = p
  · simp only [shear,ite_eq_left e]
    have x := unchanged b (hv p)
    exact ⟨((Run.control_cost 2 ()).seq (Run.load_cost x)).time (by decide),x⟩
  simp only [shear,ite_eq_right e]
  obtain ⟨a,d⟩ := mulSub_cost (hv k) (hv p) (hc k)
  exact ⟨((Run.control_cost 2 ()).seq a).time (by decide),d⟩

theorem change_cost {op : Op n} (h : r ≤ n) (hn : 1 ≤ n)
    (a : Small S s) (e : EntryCost op s b) : Advance (change op S) s (updateWork n b) := by
  have left := Run.dense_cost (f := fun i ↦ op (S.A.row i)) hn
    (fun i j ↦ (e _ (a.data i) j).1)
  have right := Run.dense_cost (f := fun i ↦ op (S.U.row i)) hn
    (fun i j ↦ (e _ (a.acc i) j).1)
  have le : 2^(s+b+1) ≤ (2:ℕ)^(s+updateWork n b) := pow_mono (by unfold updateWork; omega)
  refine ⟨(left.seq (right.seq (Run.control_cost 4 _))).mono ?_ le,
    ⟨fun i j ↦ (e _ (a.data i) j).2.trans le,fun i j ↦ (e _ (a.acc i) j).2.trans le⟩⟩
  unfold updateWork
  nlinarith [Nat.mul_le_mul_right n h]

theorem normalize_cost (h : r ≤ n) (hn : 1 ≤ n) (a : Small S s)
    (i : Fin r) (j : Fin n) (b : ℕ) : Advance (normalize 0 i j S) s (work n b) := by
  have test := Run.lt_cost (a.data i j) (y := 0) (by simp)
  unfold normalize
  dsimp only
  split
  · exact (((change_cost h hn a (negate_cost j s b)).pre (Run.control_cost 4 ())).pre test).mono
      (by unfold work updateWork; omega)
  exact (((Advance.skip 4 a).pre (Run.control_cost 4 ())).pre test).mono (by unfold work; omega)

end GroupOptimization.GeneralDeltaIP.Paper.S2.Bareiss.Completion
