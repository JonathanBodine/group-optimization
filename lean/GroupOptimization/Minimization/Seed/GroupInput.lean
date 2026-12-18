import GroupOptimization.Minimization.Seed.Labels

namespace GroupOptimization.GroupSFM.Machine.Seed.Labels

open Problem
attribute [local instance] Problem.add

def desc (I : Problem.{0}) : Value :=
  .pair (.pair (.mask I.d.required) (.mask I.d.excluded)) (.list Value.arc I.d.arcs)

def addTable (I : Problem.{0}) : Value :=
  .vec I.m fun i ↦ .vec I.m fun j ↦ .element I.e (I.e i + I.e j)

def source (I : Problem.{0}) : Value :=
  .pair (desc I) (.pair (addTable I) (.labels I.e I.g))

def startEnv : Env Problem.{0} :=
  ⟨oracle,dim,source,fun _ _ ↦ True,
    Problem.env.words.mono fun I ↦ by
      change (source I).words ≤ I.input.words
      simp only [source,desc,addTable,input,Value.presentation,Value.group,Value.words]
      omega,
    (Small.const 0).mono fun I ↦ by
      simp [source,desc,addTable,Value.list,Value.arc,Value.element,Value.labels,
        Value.groupIndex,Value.width]⟩

/-- The identity is the unique idempotent entry on the diagonal. -/
theorem identityIndex : SP startEnv (fun I ↦ .element I.e 0) := by
  have h : SP startEnv source := Run.arg _
  have table : SP startEnv (fun I ↦ .vec I.m fun i ↦ .vec I.m fun j ↦
      .element I.e (I.e i + I.e j)) := h.snd.fst
  let z := fun I : Problem.{0} ↦ (I.e.symm 0).val
  let s := fun (I : Problem.{0}) (k : ℕ) ↦ Value.idx (if z I < k then z I else 0)
  have hs : Storage startEnv Problem.m s (fun _ _ _ ↦ True) := by
    constructor
    · refine (table.len.words.pull Sigma.fst).mono fun i ↦ ?_
      have hz : z i.1 < i.1.m := (i.1.e.symm 0).isLt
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
    have : z I < I.m := (I.e.symm 0).isLt
    exact congrArg Value.idx (ite_eq_left this)

def domain := startEnv.on (fun I ↦ I.d.empty = false)

theorem load : Lift domain Problem.env Subtype.val := by
  have l := liftOn startEnv (fun I ↦ I.d.empty = false)
  have h : SP domain (fun I ↦ source I.1) := Run.arg _
  refine ⟨fun _ ↦ rfl,rfl,fun _ _ _ ↦ trivial,?_⟩
  exact (((Run.no domain).both h.fst).both (((identityIndex.pull l).both h.snd.fst).both
    h.snd.snd)).congr fun u ↦ by
      change Value.pair (.pair (.bit false) (desc u.val)) _ = u.val.input
      simp only [input, Value.presentation, show u.val.d.empty = false from u.2]
      rfl

end GroupOptimization.GroupSFM.Machine.Seed.Labels
