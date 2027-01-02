import TrimodularIP.RecoveryCode.Solver
import TrimodularIP.RecoveryCode.CramerWindow
import TrimodularIP.RecoveryCode.CramerCode
import TrimodularIP.RecoveryCode.OrderedHistory

/-! # Recovery using Cramer's bound and an explicit width budget -/

noncomputable section

namespace GroupOptimization.TrimodularIP.UnitBox.Recovery

open Matrix Finset Circuits Polyhedra IP GroupConstrainedIP Certificates GroupSFM GroupSFM.Machine
open Short Program Margin
open scoped Classical

theorem cramerCountCode {Ω : Type} {E : Env Ω} {n W : Ω → ℕ}
    (hn : SP E (fun i ↦ .idx (n i))) (hw : SP E (fun i ↦ .idx (W i))) :
    SP E (fun i ↦ .idx (cramerCount (n i) (W i))) :=
  ((((hn.mul hn).add ((hw.add (Run.one E)).mul hn)).add hn).add hw).add (Run.const E 2)

structure CramerRequest extends Request where
  W : ℕ
  bound : (X.encoded w).width ≤ W

namespace CramerRequest

def input (i : CramerRequest) := Value.pair (.idx i.W) (i.X.encoded i.w)

def scale (i : CramerRequest) := i.m + i.n + i.W

def search (i : CramerRequest) : Search :=
  ⟨i.m, i.n, i.X, i.w, -(i.X.objectiveBound i.w : ℤ), (i.X.objectiveBound i.w : ℤ) + 1,
    cramerCount i.n i.W, i.valid, cramerWindow i.valid i.bound⟩

/-- In positive dimension the schedule of questions depends only on the original
unit-box data and the tester. A larger width budget can add idle iterations. -/
def counted (D : Driver) (i : CramerRequest) (out : Value) : Prop :=
  i.X.reply i.w out ∧ (0 < i.n →
    let tree := orderedSeries i.X i.w (i.m + 1) 0
    let answer := fun p : ℕ × UnitBox (Fin i.m) i.n × ℤ ↦ D.test p.2.1 i.w p.2.2 p.1
    out = (D.history i.search (i.m + 1)).data ∧
    tree.run answer = some out ∧
    tree.count answer = ∑ j ∈ range (i.m + 1), D.questions i.search j ∧
    ∀ R, 2 ≤ R → WeightBoundAt R →
      tree.count answer ≤ Nat.clog 2 R *
        (1 + Nat.clog 2 (2 * i.X.objectiveBound i.w + 1) + i.m))

theorem sized : Time scale (fun i ↦ size i.input) := by
  have hm : Time scale (fun i ↦ i.m) := Small.base.mono fun i ↦ by unfold scale; omega
  have hn : Time scale (fun i ↦ i.n) := Small.base.mono fun i ↦ by unfold scale; omega
  have row := (hn.add hn).add (.const 1)
  have rhs := (hm.add hm).add (.const 1)
  have mat := ((hm.mul row).add hm).add (.const 1)
  have enc : Time scale (fun i ↦ (i.X.encoded i.w).words) := by
    simp only [encoded_words]
    exact (mat.add ((rhs.add ((rhs.add row).add (.const 1))).add (.const 1))).add (.const 1)
  have hw : Time scale W := Small.base.mono fun i ↦ Nat.le_add_left ..
  have idx : Time scale (fun i ↦ size (.idx i.W)) := hw.add (.const 1)
  exact ((idx.add (enc.add (hw.mono fun i ↦ i.bound))).add (.const 1)).mono fun i ↦ size_pair ..

theorem fullRun (D : Driver) (mass : WeightOfChargedCircuits) :
    Computes (binaryEnv input) (counted D) := by
  have a : Binary input input := Act.arg _ rfl
  let C := fun i : CramerRequest ↦ i.n = 0
  refine branchAct (C := C) (Act.empty (Act.len a.snd.snd.snd.snd)) ?_ ?_
  · let π := Subtype.val (p := C)
    obtain ⟨y,act,ok⟩ := emptyCode (X := fun i ↦ (π i).X) (w := fun i ↦ (π i).w) (a.snd.pull π)
      (fun i ↦ i.property)
    exact ⟨y,act,fun i ↦ ⟨ok i,fun hn ↦ False.elim (Nat.ne_of_gt hn i.property)⟩⟩
  let π := Subtype.val (p := fun i ↦ ¬C i)
  let X := fun i ↦ (π i).X
  let w := fun i ↦ (π i).w
  have hx := fun i ↦ (π i).valid
  have hn : ∀ i, 0 < (π i).n := fun i ↦ Nat.pos_of_ne_zero i.property
  have arg := a.pull π
  have seed : Binary (fun i ↦ (π i).input) (fun _ ↦ Seed.seed true) :=
    seedOfBox (X := X) (w := w) hx hn arg.snd
  have hb := Binary.map seed arg.snd fun _ d ↦ cramerBoundsCode (X := X) (w := w) d
  have hk := Binary.map seed arg fun _ d ↦ cramerCountCode d.snd.snd.snd.snd.len d.fst
  let J := fun i ↦ (π i).search
  have prepare : Binary (fun i ↦ (π i).input) (fun i ↦ (J i).input) :=
    seed.pair (arg.snd.pair (hb.pair hk))
  refine ⟨_,prepare.seq (Binary.pull (D.runExact mass) J),fun i ↦ ?_⟩
  obtain ⟨hr,ok,hc,hl⟩ := D.counted (J i) mass rfl rfl
  exact ⟨ok,fun _ ↦ ⟨rfl,hr,hc,hl⟩⟩

/-- The caller supplies only the original unit-box instance and a width
allowance. The program prepares both endpoints and the iteration budget. -/
theorem solveCounted (G : Driver) (mass : WeightOfChargedCircuits) :
    ∃ (q : ICode) (d e : ℕ), ∀ i : CramerRequest,
      GroupConstrainedIP.Runs q d e i.scale i.input (counted G i) := by
  obtain ⟨y,h,ok⟩ := fullRun G mass
  have hs := CramerRequest.sized
  have hw : Time CramerRequest.scale (fun i ↦ i.input.words) :=
    hs.mono fun _ ↦ Nat.le_add_right ..
  let D := make CramerRequest.scale CramerRequest.input hw
  have act : Act D y := Binary.rescale (P := D.pre) h hs
  exact Act.finish (N := CramerRequest.scale) (src := CramerRequest.input)
    (h := hw) (accept := counted G) act ok

end CramerRequest

/-- W is supplied as data. The code uses the uncompressed objective and
charges the search to the dimensions and this supplied width bound. -/
theorem cramerSolver (tests : PaddedTests) (mass : WeightOfChargedCircuits) :
    ∃ (q : ICode) (d e : ℕ), ∀ {m n : ℕ} (X : UnitBox (Fin m) n) (w : Vec ℤ n),
      (overQ X.Q).rank = n → RankMinors X.Q 3 → ∀ W, (X.encoded w).width ≤ W →
      GroupConstrainedIP.Runs q d e (m + n + W) (.pair (.idx W) (X.encoded w)) (X.reply w) := by
  obtain ⟨G⟩ := driver tests
  obtain ⟨q,d,e,run⟩ := CramerRequest.solveCounted G mass
  refine ⟨q,d,e,fun {m n} X w hr hm W hb ↦ ?_⟩
  obtain ⟨t,y,he,hc,ht,hw,ok⟩ := run ⟨⟨m,n,X,w,hr,hm⟩,W,hb⟩
  exact ⟨t,y,he,hc,ht,hw,ok.1⟩

end GroupOptimization.TrimodularIP.UnitBox.Recovery
