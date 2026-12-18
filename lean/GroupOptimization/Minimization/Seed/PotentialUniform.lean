import GroupOptimization.Minimization.Seed.Counter
import GroupOptimization.Minimization.Seed.Simulation
import GroupOptimization.Minimization.Seed.PotentialOutput

namespace GroupOptimization.GroupSFM.Machine.Seed

namespace Pot

open GroupOptimization.GroupSFM.Height Height.Instance
attribute [local instance] IndexedLabels.add

def data (I : Instance.{0}) : Value :=
  .pair (.idx I.o.val) (.list Value.arc I.A)

def labels (I : Instance.{0}) : Value :=
  .pair (.fixedTable I.L.e) (.pair (.labels I.L.e I.L.g) (.element I.L.e I.L.r))

def source (I : Instance.{0}) := (data I).pair (labels I)

def raw (I : Instance.{0}) := (labels I).pair (data I)

def startEnv : Env Instance.{0} :=
  ⟨oracle,scale,source,fun _ _ ↦ True,
    Height.Instance.env.words.mono fun I ↦ by
      change (source I).words ≤ I.input.words
      simp only [source,data,labels,input,IndexedLabels.input,Value.group,
        Value.fixedTable,Value.groupIndex,Value.element,Value.words]
      omega,
    (Small.const 0).mono fun I ↦ by
      simp [source,data,labels,Value.fixedTable,Value.labels,Value.element,Value.groupIndex,
        Value.list,Value.arc,Value.width]⟩

/-- The identity is the unique idempotent entry on the diagonal. -/
theorem identityIndex : SP startEnv (fun I ↦ .element I.L.e 0) := by
  have h : SP startEnv source := Run.arg _
  have table : SP startEnv (fun I ↦ .vec I.L.m fun i ↦ .vec I.L.m fun j ↦
      .element I.L.e (I.L.e i + I.L.e j)) := h.snd.fst
  let z := fun I : Instance.{0} ↦ (I.L.e.symm 0).val
  let s := fun (I : Instance.{0}) (k : ℕ) ↦ Value.idx (if z I < k then z I else 0)
  have hs : Storage startEnv (fun I ↦ I.L.m) s (fun _ _ _ ↦ True) := by
    constructor
    · refine (table.len.words.pull Sigma.fst).mono fun i ↦ ?_
      have hz : z i.1 < i.1.L.m := (i.1.L.e.symm 0).isLt
      simp only [s,Value.words]
      split <;> omega
    · exact .const 0
  refine (table.len.fold (s := s) ?_ hs ?_).congr ?_
  · exact (Run.zero _).congr fun _ ↦ by simp [s]
  · intro D l hi state
    have row := (table.pull l).get (i := fun i ↦ i.2) hi
    have cell := row.get (i := fun i ↦ i.2) hi
    have hd := cell.eq hi
    have ok := hd.iff (B := fun i ↦ z i.1 = i.2.val) fun i ↦ by
      simp only [z, ← Fin.ext_iff, Equiv.symm_apply_eq]
      simp [eq_comm]
    refine (ok.ite hi state).congr fun i ↦ ?_
    simp only [s]
    split_ifs <;> congr 1 <;> omega
  · intro I
    have : z I < I.L.m := (I.L.e.symm 0).isLt
    exact congrArg Value.idx (ite_eq_left this)


def restricted (K : ℕ) := startEnv.on (fun I ↦ k I ≤ K)

theorem load (K : ℕ) : Lift (restricted K) (small K) id := by
  have l := liftOn startEnv (fun I ↦ k I ≤ K)
  have h : SP (restricted K) (fun I ↦ source I.1) := Run.arg _
  refine ⟨fun _ ↦ rfl,rfl,fun _ _ _ ↦ trivial,?_⟩
  exact (((identityIndex.pull l).both h.snd.fst).both h.snd.snd).both h.fst

theorem swap_short {N B : ℕ} {o : Oracle} {x y : Value}
    (hw : (x.pair y).words ≤ N) (hb : (x.pair y).width ≤ B) :
    Short o N B (y.pair x) (.pair right left) (x.pair y) 4 := by
  simp only [Value.words,Value.width] at hw hb
  have a : Short o N B (y.pair x) right x 1 := by
    apply Short.prim rfl <;> (try simp only [Value.words,Value.width]) <;> omega
  have b : Short o N B (y.pair x) left y 1 := by
    apply Short.prim rfl <;> (try simp only [Value.words,Value.width]) <;> omega
  have h := a.pair b (by omega) (by omega) (by omega)
  exact h

theorem uniform (K : ℕ) :
    ∃ (p : Code) (c b : ℕ), ∀ I : Instance.{0}, k I ≤ K →
      ∃ t, Exec I.oracle p (raw I) t (output (result I)) ∧
        t.time ≤ (I.dim+2)^(c*I.L.m) ∧ t.bits ≤ (I.dim+2+t.seen)^(b*I.L.m) := by
  obtain ⟨p,t,h,fit,_⟩ := (bounded K).pull (load K)
  have hu : Time (restricted K).N (fun u ↦ unitCost (t u).time) :=
    (((Small.const 8).mul fit.time).add (.const 80)).pow 2
  have bound : Time (restricted K).N (fun u ↦
      (t u).time * factor (t u).time + (6*(t u).time+58) * unitCost (t u).time) :=
    (fit.time.mul ((Small.const 64).mul hu)).add
      ((((Small.const 6).mul fit.time).add (.const 58)).mul hu)
  obtain ⟨c,hc⟩ := bound.bound
  obtain ⟨b,hb⟩ := fit.bits.max (.const 3)
  refine ⟨.comp (.pair right left) (.comp prepare p), 13*c, 13*b, fun I hem ↦ ?_⟩
  let u : {I : Instance.{0} // k I ≤ K} := ⟨I,hem⟩
  have hi : Trace I.oracle false p (source I) (t u) (output (result I)) := h u
  obtain ⟨r,hr,rt,rb,rs⟩ := hi.simulate (le_max_right (t u).bits 3) le_rfl (le_max_left _ _)
  have prep : Short I.oracle (t u).time (max (t u).bits 3) (source I) prepare
      (.pair (seed false) (source I)) (6*(t u).time+52) :=
    prepare_short (x := data I) (z := .pair (.labels I.L.e I.L.g) (.element I.L.e I.L.r))
      (v := fun i ↦ .vec I.L.m fun j ↦ .element I.L.e (I.L.e i + I.L.e j))
      I.L.positive hi.sized.2.1 (hi.sized.2.2.1.trans (le_max_left _ 3))
  have pre : Short I.oracle (t u).time (max (t u).bits 3) (raw I) (.pair right left) (source I) 4 :=
    swap_short hi.sized.2.1 (hi.sized.2.2.1.trans (le_max_left _ 3))
  obtain ⟨q,hq,qt,qb,qs⟩ := prep
  obtain ⟨s,hs,st,sb,ss⟩ := pre
  refine ⟨_,.comp hs (.comp hq hr), le_trans ?_ (le_trans (hc u) ?_), ?_⟩
  · have := positiveCost (t u).time
    rw [Nat.add_mul] at qt
    simp only [Cost.join,Nat.add_mul]
    omega
  · change (workSize I.dim I.L.m + 2)^c ≤ _
    simpa only [Nat.add_zero] using work_exponent I.L.positive I.dim 0 c
  · simp only [Cost.join,qs,rs,ss,Nat.zero_max]
    exact ((max_le sb (max_le qb rb)).trans (hb u _ ⟨trivial,le_rfl⟩)).trans
      (work_exponent I.L.positive I.dim _ b)

end Pot

end GroupOptimization.GroupSFM.Machine.Seed
