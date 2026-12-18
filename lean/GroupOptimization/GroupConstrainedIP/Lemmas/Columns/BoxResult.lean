import GroupOptimization.GroupConstrainedIP.Lemmas.Columns.BoxInitial

noncomputable section
namespace GroupOptimization.GroupConstrainedIP

open Polyhedra Matrix IP GroupSFM GroupSFM.Machine

namespace Columns.Box

variable {h : ℕ} {Φ : Poly}

theorem discreteUnit :
    ∃ p, Seed.Integral.Runs (@env h Φ).N env.pre src p
      (fun I ↦ .pair (Seed.seed false) I.src) := by
  have fit : Seed.Integral.Fits (@env h Φ).N env.pre src := ⟨env.words,env.width⟩
  have same := fit.first.pair fit.second
  have box := fit.second
  have row := box.comp box.out.first
  have label := row.comp row.out.first
  have table := label.comp label.out.first
  have padded := same.pair (table.pair same)
  have start := padded.comp (Seed.Integral.start (fun I ↦ I.mp) padded.out)
  exact ⟨_,(start.comp start.out.first).pair same⟩

theorem assembled (d : ℕ) (hs : ∀ I : Box h Φ, I.W.Short (I.radius d)) :
    ∃ p, Seed.Integral.Runs (@env h Φ).N env.pre src p (fun I ↦ I.output d) := by
  let E := @env h Φ
  have arg : Seed.SP E src := Seed.Run.arg E
  have isEmpty : Seed.SP E (fun I ↦ .bit (decide I.noCols)) :=
    arg.snd.snd.fst.len.eq (Seed.Run.zero E)
  obtain ⟨p,test⟩ := Seed.Integral.discrete (fun _ ↦ rfl) isEmpty
  obtain ⟨q,prep⟩ := Seed.Integral.discrete (fun _ ↦ rfl) (@initProgram h Φ)
  obtain ⟨r,solve⟩ := Seed.Integral.simulated
    ((program d hs).pull (E.on_lift (fun I ↦ ¬ I.noCols)) (fun _ ↦ rfl))
  have stitched := prep.comp solve
  obtain ⟨code,both⟩ := Seed.Integral.split (E := E) (a := fun I : Box h Φ ↦ I.output d)
    (C := noCols) test (Seed.Integral.discrete (fun _ ↦ rfl) (emptyProgram d))
    ⟨_,stitched⟩
  obtain ⟨_,unit⟩ := @discreteUnit h Φ
  exact ⟨_,unit.comp both⟩

theorem solve (h : ℕ) (Φ : Poly) :
    ∃ (q : ICode) (d e : ℕ), ∀ I : Box h Φ,
      Runs q d e I.size I.src (ContributionList I.L I.A I.c.val I.W.lo I.W.hi) := by
  -- The supplied width itself is part of the dimension sum.
  let k := 1
  have hs (I : Box h Φ) : I.W.Short (I.radius k) := by
    intro i
    have := I.gap i
    simp only [radius, k, pow_one, size]
    omega
  obtain ⟨q,t,he,ht,e,hb⟩ := assembled k hs
  obtain ⟨d,hd⟩ := ht.bound
  refine ⟨q,d,e,fun I ↦ ⟨t I,I.output k,he I,(Seed.Integral.noCalls (he I)).1,
    ?_,?_,I.correct (hs I)⟩⟩
  · rw [one_mul]; exact hd I
  · rw [one_mul]; exact hb I I.src.width le_rfl

end Columns.Box

end GroupOptimization.GroupConstrainedIP
