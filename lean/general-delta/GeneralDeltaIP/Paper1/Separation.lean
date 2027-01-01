import GeneralDeltaIP.Paper1.Solver
import GeneralDeltaIP.Paper1.Fuel
import GeneralDeltaIP.FactorTable.Results

/-! # Actual optimization over the tabulated product group at modulus m -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Paper.S1.Slice

open Matrix Finset GroupSFM GroupSFM.Machine GroupConstrainedIP
open scoped Classical

variable {I : Slice} {m M : ℕ} {xs : List I.Point} {qs : List I.Query} {p : I.Quote}

open Polyhedra IP Certificates Gain.PriceLP TrimodularIP.Program TrimodularIP.Margin
variable {Ω : Type} {E : Env Ω} {A : Ω → Slice} {k : Ω → ℕ}
    {ys : ∀ i, List (A i).Point} {vs : ∀ i, (A i).Point} {ps : ∀ i, (A i).Quote}

open Gain.FactorTable
variable {D R g : ℕ}

def ask (I : Slice) (m : ℕ) : Gain.Task := { I.J with S := m }

def box (I : Slice) (hm : 0 < m) (p : I.Quote) : Center.Data :=
  ⟨I.J.h,I.J.n,extend (I.ask m) hm,⟨I.J.T,I.J.f,fun _ ↦ some 0,fun i ↦ some (I.u i)⟩,
    whole (-I.objective p)⟩

theorem correct_box (hm : 0 < m) (p : I.Quote) (x : I.Point) :
    (I.box hm p).problem.Feasible x ↔ I.Xm m x := by
  have he : Gain.label (extend (I.ask m) hm).γ x = (extend (I.ask m) hm).r ↔
      Gain.label I.J.L.γ x = I.J.L.r ∧ I.congruent m x :=
    (Gain.FactorTable.correct (I.ask m) hm).2 x |>.trans
      (Gain.augmentedLabel_iff m I.J.W I.J.L.γ I.J.t I.J.L.r x)
  change (I.J.T *ᵥ x = I.J.f ∧ Within (fun _ ↦ some 0) (fun i ↦ some (I.u i)) x) ∧
    Gain.label (extend (I.ask m) hm).γ x = (extend (I.ask m) hm).r ↔ _
  rw [he]
  simp only [Within, Option.some.injEq,forall_eq', Xm,X,Set.mem_Icc,Pi.le_def, Pi.zero_apply]
  tauto

theorem box_ready (hm : 0 < m) (p : I.Quote) (h : m ≤ M) (hr : I.J.r ≤ R)
    (hg : I.J.L.m ≤ g) (lin : LinearIndependent ℚ (overQ I.J.T).row)
    (cap : Cap.AtMost (Cap.rowSpace I.J.T) D) : Ready D (g * M ^ R) (I.box hm p) := by
  refine ⟨lin,cap,?_⟩
  exact Nat.mul_le_mul hg ((Nat.pow_le_pow_left h _).trans (Nat.pow_le_pow_right (hm.trans_le h) hr))

theorem cost_eq (hm : 0 < m) (p : I.Quote) (x : I.Point) :
    evaluate (I.box hm p).c.val x = -((I.objective p ⬝ᵥ x : ℤ) : ℚ) := by
  simp [box,IP.evaluate,whole_val,intVec,dotProduct,mul_comm,Finset.sum_neg_distrib]
  rfl

theorem reply (hm : 0 < m) (p : I.Quote) (z : Answer I.J.n)
    (h : (I.box hm p).problem.Correct z) :
    ∃ y, I.maximizes m p y ∧ z = (match y with | none => .infeasible | some x => .optimal x) := by
  cases z with
  | infeasible =>
    exact ⟨none,fun ⟨x,hx⟩ ↦ h _ ((correct_box hm p x).mpr hx),rfl⟩
  | optimal x =>
    refine ⟨some x,⟨(correct_box hm p x).mp h.1,fun y hy ↦ ?_⟩,rfl⟩
    have e : evaluate (I.box hm p).c.val x ≤ evaluate (I.box hm p).c.val y :=
      h.2 y ((correct_box hm p y).mpr hy)
    simpa only [cost_eq,neg_le_neg_iff,Int.cast_le] using e
  | unbounded x d =>
    have he : d = 0 := funext fun j ↦ le_antisymm (h.2.1.1.2.2 j _ rfl) (h.2.1.1.2.1 j _ rfl)
    have e : evaluate (I.box hm p).c.val d < 0 := h.2.2
    rw [cost_eq,he,dotProduct_zero,Int.cast_zero,neg_zero] at e
    exact (lt_irrefl _ e).elim

def slope (p : I.Quote) : Gain.Price I.J.r := ⟨p.den, fun j ↦ p.num j.succ, p.pos⟩

theorem slope_code (a : SP E fun i ↦ (A i).input) (pr : SP E fun i ↦ (ps i).encode) :
    SP E (fun i ↦ (slope (I := A i) (ps i)).encode) := by
  refine pr.fst.both (a.fst.snd.fst.snd.len.vector fun F l j ↦ ?_)
  exact (pr.snd.pull l).entry (j := fun i ↦ i.2.succ) (j.add (.one F))

theorem objective_code (a : SP E fun i ↦ (A i).input) (pr : SP E fun i ↦ (ps i).encode) :
    SP E (fun i ↦ .integerVector ((A i).objective (ps i))) :=
  Gain.StepCode.objective (p := fun i ↦ slope (I := A i) (ps i)) a.fst.snd.fst.fst
    a.snd.snd.snd (slope_code a pr)


theorem box_act (hr : ∀ i, (A i).J.r ≤ R) (hp : ∀ i, 0 < k i) (hub : ∀ i, k i ≤ M)
    (ha : Act E fun i ↦ (A i).input) (hk : Act E fun i ↦ .idx (k i))
    (pr : Act E fun i ↦ (ps i).encode) :
    Act E (fun i ↦ ((A i).box (hp i) (ps i)).input) := by
  have a := ha.fst
  have code := Gain.FactorTable.program (J := fun i ↦ (A i).ask (k i)) R M hr hp hub
    (a.fst.pair (a.snd.fst.pair (hk.pair a.snd.snd.snd)))
  refine code.pair (mapAct a.fst (ha.pair pr) fun F t ↦ ?_)
  have d := t.fst.fst.snd.snd.snd.snd
  have u := t.fst.snd.fst
  have lower : SP F (fun i ↦ .ends fun _ : Fin (A i).J.n ↦ some 0) := by
    refine u.len.vec fun B _ _ ↦ ?_
    exact ((Run.yes B).both (.zeroQ B)).congr fun _ ↦ by simp [Value.endpoint]
  have upper : SP F (fun i ↦ .ends fun j ↦ some ((A i).u j)) := by
    refine u.len.vec fun B l j ↦ ?_
    exact (Run.yes B).both ((u.pull l).entry j)
  exact d.fst.both (d.snd.fst.both (lower.both (upper.both (integralCode
    (negProgram (objective_code (A := A) (ps := ps) t.fst t.snd))))))

theorem as_point {v : ∀ i, Option (A i).Point}
    (h : SP E fun i ↦ .ipAnswer (n := (A i).J.n)
      (match v i with | none => .infeasible | some y => .optimal y)) :
    SP E fun i ↦ (A i).pointOut (v i) := by
  have t : SP E (fun i ↦ .pair (.bit (v i).isSome)
      (match v i with | none => .bit false | some x => .pair (.bit false) (.integerVector x))) :=
    h.congr fun i ↦ by cases v i <;> rfl
  apply t.fst.holds.branchOn
  · intro B l
    have ex (i : {i // (v i).isSome = true}) : ∃ y, v i.val = some y :=
      Option.isSome_iff_exists.mp i.property
    choose y he using ex
    have body : SP B (fun i ↦ .pair (.bit false) (.integerVector (y i))) :=
      (t.snd.pull l).congr fun i ↦ by rw [he]
    exact ((Run.yes B).both body.snd).congr fun i ↦ by rw [he]; rfl
  intro B _
  refine ((Run.no B).both (.no B)).congr fun i ↦ ?_
  have := i.property
  cases e : v i.1 <;> first | rfl | simp_all

theorem optimize (hD : 0 < D) (hg : 0 < g) (hm : 0 < M)
    (hr : ∀ i, (A i).J.r ≤ R) (hp : ∀ i, 0 < k i) (hub : ∀ i, k i ≤ M)
    (group : ∀ i, (A i).J.L.m ≤ g)
    (lin : ∀ i, LinearIndependent ℚ (overQ (A i).J.T).row)
    (cap : ∀ i, Cap.AtMost (Cap.rowSpace (A i).J.T) D)
    (ha : Act E fun i ↦ (A i).input) (hk : Act E fun i ↦ .idx (k i))
    (pr : Act E fun i ↦ (ps i).encode) :
    ∃ y : ∀ i, Option (A i).Point, (Act E fun i ↦ (A i).pointOut (y i)) ∧
      ∀ i, (A i).maximizes (k i) (ps i) (y i) := by
  let G := g * M ^ R
  let B := fun i ↦ (A i).box (hp i) (ps i)
  obtain ⟨a,near⟩ := boundedDistance D hD
  have solver := (Pricing.binarySolver D G hD (Nat.mul_pos hg (pow_pos hm R)) a).narrow
  have ready (i) : Ready D G (B i) :=
    box_ready (hp i) (ps i) (hub i) (hr i) (group i) (lin i) (cap i)
  have dim : Time E.N (fun i ↦ (B i).size) := by
    have d := indexBound ha.fst.snd.snd.snd.snd.fst.len
    exact ((d.add (indexBound ha.snd.fst.len)).add (.const G)).mono fun i ↦
      Nat.add_le_add le_rfl (ready i).small
  obtain ⟨v,act,ok⟩ := Local.run (K := B) solver ha.fst.fst
    (box_act (A := A) (ps := ps) hr hp hub ha hk pr) dim ready
    (fun i ↦ near _ (ready i).cap)
  choose z he valid using ok
  choose y hy ey using fun i ↦ reply (hp i) (ps i) (z i) (valid i)
  refine ⟨y,mapAct ha.fst.fst act (fun _ t ↦ as_point (A := A) (v := y) ?_),hy⟩
  exact t.congr fun i ↦ by rw [he,ey]; cases y i <;> rfl
end GroupOptimization.GeneralDeltaIP.Paper.S1.Slice
