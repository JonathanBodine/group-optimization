import GroupOptimization.GroupConstrainedIP.Lemmas.Lattice.ClassStart

noncomputable section
namespace GroupOptimization.GroupConstrainedIP

open Polyhedra Matrix IP GroupSFM GroupSFM.Machine

namespace Classes

theorem discreteUnit :
    ∃ p, Seed.Integral.Runs env.N env.pre src p
      (fun I ↦ .pair (Seed.seed false) I.src) := by
  have fit : Seed.Integral.Fits env.N env.pre src := ⟨env.words,env.width⟩
  have same := fit.first.pair fit.second
  have lab := fit.first.comp fit.first.out.first
  have table := lab.comp lab.out.first
  have padded := same.pair (table.pair same)
  have start := padded.comp (Seed.Integral.start (fun I ↦ (I.L.e.symm 0).pos) padded.out)
  exact ⟨_,(start.comp start.out.first).pair same⟩

theorem assembled :
    ∃ p, Seed.Integral.Runs env.N env.pre src p output := by
  let E := env
  have arg : Seed.SP E src := Seed.Run.arg E
  have isEmpty : Seed.SP E (fun I ↦ .bit (decide I.empty)) := arg.fst.snd.len.eq (Seed.Run.zero E)
  obtain ⟨p,test⟩ := Seed.Integral.discrete (fun _ ↦ rfl) isEmpty
  obtain ⟨q,prep⟩ := Seed.Integral.discrete (fun _ ↦ rfl) initProgram
  obtain ⟨r,solve⟩ := Seed.Integral.simulated
    (program.pull (E.on_lift (fun I ↦ ¬ I.empty)) (fun _ ↦ rfl))
  obtain ⟨code,both⟩ := Seed.Integral.split (E := E) (a := output)
    (C := empty) test (Seed.Integral.discrete (fun _ ↦ rfl) emptyProgram) ⟨_,prep.comp solve⟩
  obtain ⟨_,unit⟩ := discreteUnit
  exact ⟨_,unit.comp both⟩

end Classes

end GroupOptimization.GroupConstrainedIP
