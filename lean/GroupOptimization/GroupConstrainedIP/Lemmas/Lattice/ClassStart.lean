import GroupOptimization.GroupConstrainedIP.Lemmas.Lattice.ClassOutput
import GroupOptimization.GroupConstrainedIP.Lemmas.Columns.BoxInitial
import GroupOptimization.Minimization.Seed.Layers

noncomputable section
namespace GroupOptimization.GroupConstrainedIP.Classes

open Polyhedra Matrix IP IP.Lattice GroupSFM GroupSFM.Machine
variable (I : Classes)

def empty := I.n = 0

instance : DecidablePred empty := fun I ↦ inferInstanceAs (Decidable (I.n = 0))

theorem emptyOrder (he : I.empty) : I.quotient.m = 1 := by
  have hn : I.n = 0 := he
  let : IsEmpty (Fin I.n) := by rw [hn]; infer_instance
  have range : Set.range (evaluate I.L.γ) = {0} := by
    ext y
    simp [Set.mem_range,evaluate,eq_comm]
  rw [I.order,range]
  simp

theorem emptyTarget (he : I.empty) : I.target.isSome ↔ I.L.r = 0 := by
  have hn : I.n = 0 := he
  let : IsEmpty (Fin I.n) := by rw [hn]; infer_instance
  have h := preimage_correct I.L.γ I.L.r
  unfold target Inverse.target
  cases e : IP.preimage I.L.γ I.L.r with
  | none =>
    rw [e] at h
    have hh := h 0
    simp only [map_zero] at hh
    simp [Ne.symm hh]
  | some x =>
    rw [e] at h
    have hh : I.L.r = 0 := h.1.symm.trans (by simp [labelHom])
    simp [hh]

theorem emptyProgram :
    Seed.SP (env.on empty) (fun I ↦ I.val.output) := by
  let E := env.on empty
  have a : Seed.SP E (fun I ↦ I.val.src) := Seed.Run.arg E
  have h := a.fst.fst
  have test := h.snd.snd.eqFin (Seed.labellingGroup h).fst
  have ok := test.iff (B := fun I ↦ I.val.target.isSome = true) fun I ↦ by
    rw [I.val.emptyTarget I.property]
    simp
  have hm : Seed.SP E (fun I ↦ .idx I.val.quotient.m) :=
    (Seed.Run.one E).congr fun I ↦ by rw [I.val.emptyOrder I.property]
  have cell (I : {I : Classes // I.empty}) (g : I.val.quotient.G) :
      Value.idx 0 = Value.groupIndex I.val.quotient.e g := by
    apply congrArg Value.idx
    have h := (I.val.quotient.e.symm g).isLt
    have hm := I.val.emptyOrder I.property
    omega
  have table : Seed.SP E (fun I ↦ .fixedTable I.val.quotient.e) := by
    refine hm.vec fun F l _ ↦ (hm.pull l).vec fun U _ _ ↦ ?_
    exact (Seed.Run.zero U).congr fun j ↦ cell _ _
  have labels : Seed.SP E (fun I ↦ .labels I.val.quotient.e I.val.quotient.γ) :=
    h.snd.fst.len.vec fun F _ _ ↦ (Seed.Run.zero F).congr fun j ↦ cell _ _
  have r : Seed.SP E (fun I ↦ .groupIndex I.val.quotient.e I.val.quotient.r) :=
    (Seed.Run.zero E).congr fun I ↦ cell I _
  exact ok.ite ((Seed.Run.yes E).both (table.both (labels.both r))) ((Seed.Run.no E).both (Seed.Run.no E))

theorem initProgram :
    Seed.SP (env.on (fun I ↦ ¬ I.empty))
      (fun I ↦ .pair (Seed.seed true) I.val.src) := by
  let E := env.on (fun I ↦ ¬ I.empty)
  have ha : Seed.SP E (fun I ↦ I.val.src) := Seed.Run.arg _
  let Ω := {I : Classes // ¬ I.empty}
  let i := fun I : Ω ↦ (⟨0,Nat.pos_of_ne_zero I.property⟩ : Fin I.val.n)
  let row := fun I : Ω ↦ I.val.B (i I)
  have hx (I : Ω) : ∃ j, row I j ≠ 0 := by
    by_contra! hall
    exact I.val.nonsingular (Matrix.det_eq_zero_of_row_eq_zero (i I) hall)
  have vec : Seed.SP E (fun I ↦ .integerVector (row I)) :=
    ha.fst.snd.get (i := i) (Seed.Run.zero _)
  have first : Seed.SP E (fun I ↦ .rat (row I (i I))) := vec.get (i := i) (Seed.Run.zero _)
  have zero : Seed.SP E (fun _ ↦ .rat 0) := (first.subQ first).congr fun _ ↦ by simp
  have sel := vec.len.selectIndex (R := fun I j ↦ row I j ≠ 0) hx fun F l hj ↦ by
    have t := (vec.pull l).get (i := fun j ↦ j.2) hj
    exact (t.eqQ (zero.pull l)).neg.iff fun _ ↦ by simp
  have v : Seed.SP E (fun I ↦ .rat (row I (Machine.pick (hx I)))) :=
    vec.get (i := fun I ↦ Machine.pick (hx I)) sel
  have nz (I : Ω) : (row I (Machine.pick (hx I)) : ℚ) ≠ 0 := by
    exact_mod_cast Machine.pick_spec (hx I)
  have unit : Seed.SP E (fun _ ↦ .rat 1) :=
    (v.divQ v nz).congr fun I ↦ by rw [div_self (nz I)]
  exact ((Seed.Run.one E).both unit).both ha

end GroupOptimization.GroupConstrainedIP.Classes
