import GroupOptimization.GroupConstrainedIP.Lemmas.Signing.SignUnit

noncomputable section
namespace GroupOptimization.GroupConstrainedIP.Resign

open Polyhedra Matrix IP GroupSFM GroupSFM.Machine
open scoped Classical
variable {n p r s : ℕ} {A : Mat ℤ p n} {B : Mat ℤ r n} {K : Fin s → Fin n}
open Certificates
namespace Task

theorem assembled : Act env answer := by
  have arg : Act env src := Act.arg env rfl
  refine arg.fst.byZero ?_ ?_
  · let E := env.on (fun I ↦ I.n = 0)
    have ha : Act E (fun I ↦ I.val.src) := Act.arg E rfl
    have hz : (fun I : {I : Task // I.n = 0} ↦ I.val.answer) =
        fun I ↦ Value.vec I.val.n fun _ ↦ .bit false := by
      funext I
      refine Value.vec_eq rfl fun i j _ ↦ ?_
      have := i.isLt
      have := I.property
      omega
    rw [hz]
    exact zeros ha.fst
  let E := env.on (fun I ↦ ¬ I.n = 0)
  let C := fun I : {I : Task // ¬ I.n = 0} ↦ I.val.present
  have a : Act E (fun I ↦ I.val.src) := Act.arg E rfl
  obtain ⟨_,v⟩ := zeros a.fst
  obtain ⟨_,same⟩ := a
  have pad := same.pair (v.pair same)
  have start := pad.comp (Seed.Integral.start (fun I ↦ Nat.pos_of_ne_zero I.property) pad.out)
  have unit := (start.comp start.out.first).pair same
  have seed : Seed.SP E (fun I ↦ I.val.src) := Seed.Run.arg _
  obtain ⟨_,check⟩ := Seed.Integral.discrete (fun _ ↦ rfl) (test seed)
  have pos : Seed.SP (E.on C) (fun I ↦ I.val.val.src) := Seed.Run.arg _
  obtain ⟨_,prep⟩ := Seed.Integral.discrete (fun _ ↦ rfl)
    (prepare pos (fun I ↦ I.property))
  have run : SP (E.on C) (fun I ↦ I.val.val.answer) := by
    refine (program.pull ((E.on_lift C).trans (env.on_lift (fun I ↦ ¬ I.n = 0)))).congr ?_
    intro I
    have h : I.val.val.present := I.property
    simp [answer,flips,h,output]
  obtain ⟨_,solve⟩ := Seed.Integral.simulated (run.integer (fun _ ↦ rfl))
  let F := E.on (fun I ↦ ¬ C I)
  have trivialCase : Seed.SP F (fun I ↦ I.val.val.answer) := by
    have l : Seed.SP F (fun I ↦ I.val.val.src) := Seed.Run.arg F
    have tab : Seed.SP F (fun I ↦ .vec I.val.val.n (fun _ ↦ .bit false)) :=
      l.fst.vec fun D _ _ ↦ Seed.Run.no D
    exact tab.congr fun I ↦ (I.val.val.blank I.property).symm
  have bothpos := prep.comp solve
  obtain ⟨_,both⟩ := Seed.Integral.split (E := E) (a := fun I : {I : Task // ¬ I.n = 0} ↦ I.val.answer)
    (C := C) check ⟨_,bothpos⟩ (Seed.Integral.discrete (fun _ ↦ rfl) trivialCase)
  exact ⟨_,unit.comp both⟩

end Task
end GroupOptimization.GroupConstrainedIP.Resign
