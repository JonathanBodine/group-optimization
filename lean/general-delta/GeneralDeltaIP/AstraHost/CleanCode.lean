import GeneralDeltaIP.AstraHost.Clean

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Astra.Host

open Matrix Module GroupSFM GroupSFM.Machine GroupConstrainedIP
open Polyhedra IP GroupConstrainedIP.Certificates TrimodularIP.Margin TrimodularIP.Program
open scoped Classical

namespace Code

variable {Ω : Type*} {E : Env Ω} {p n : Ω → ℕ}
    {A : ∀ u, Mat ℤ (p u) (n u)} {i j : ∀ u, Fin (n u)}

theorem colZero (a : SP E (fun u ↦ .mat (overQ (A u))))
    (x : SP E (fun u ↦ .idx (i u).val)) :
    SP E (fun u ↦ .bit (decide ((A u).col (i u) = 0))) := by
  refine (a.len.all (R := fun u l ↦ A u l (i u) = 0) ?_).iff fun _ ↦ funext_iff.symm
  intro D l h
  refine ((((a.pull l).line h).entry (x.pull l)).eqQ (Run.literalInt D 0)).iff fun _ ↦ ?_
  simp [overQ]

theorem colDir (a : SP E (fun u ↦ .mat (overQ (A u))))
    (x : SP E (fun u ↦ .idx (i u).val)) (y : SP E (fun u ↦ .idx (j u).val)) :
    SP E (fun u ↦ .bit (decide (Dir ((A u).col (i u)) ((A u).col (j u))))) := by
  have b : SP E (fun u ↦ .bit (decide (∀ l, A u l (i u) = A u l (j u)))) := by
    refine a.len.all (R := fun u l ↦ A u l (i u) = A u l (j u)) fun D v h ↦ ?_
    have z := (a.pull v).line h
    exact ((z.entry (x.pull v)).eqQ (z.entry (y.pull v))).iff fun _ ↦ by simp [overQ]
  have c : SP E (fun u ↦ .bit (decide (∀ l, A u l (i u) = - A u l (j u)))) := by
    refine a.len.all (R := fun u l ↦ A u l (i u) = - A u l (j u)) fun D v h ↦ ?_
    have z := (a.pull v).line h
    exact ((z.entry (x.pull v)).eqQ ((Run.literalInt D 0).subQ (z.entry (y.pull v)))).iff
      fun _ ↦ by simp only [overQ,Matrix.map_apply,Int.coe_castRingHom,Int.cast_zero,zero_sub,← Int.cast_neg,Int.cast_inj]
  exact (b.disj c).iff fun _ ↦ or_congr funext_iff.symm funext_iff.symm

theorem keep (a : SP E (fun u ↦ .mat (overQ (A u)))) (n' : SP E (fun u ↦ .idx (n u))) :
    SP E (fun u ↦ .mask (Clean.keep (A u))) := by
  refine n'.mask fun D l x ↦ ?_
  have h := a.pull l
  have u := (colZero h x).neg
  refine (u.conj ((n'.pull l).all
    (R := fun t j ↦ Dir ((A t.1).col t.2) ((A t.1).col j) → t.2 ≤ j) ?_)).iff fun _ ↦ by
      simp [Clean.keep]
  intro F v y
  have p := colDir (h.pull v) (x.pull v) y
  exact (p.neg.disj ((x.pull v).le y)).iff fun _ ↦ by rw [imp_iff_not_or]; rfl

theorem clean (a : SP E (fun u ↦ .mat (overQ (A u)))) (n' : SP E (fun u ↦ .idx (n u))) :
    SP E (fun u ↦ .pair (.idx (Clean.count (A u))) (.mat (overQ (Clean.matrix (A u))))) := by
  have h := cols a.len.representingSeparation_aux_identityZ a
  have t := keep h (a.len.add n')
  exact t.card.both (h.representingSeparation_aux_columnsZ (t.orderedIndices fun _ ↦ rfl))

end Code

end GroupOptimization.GeneralDeltaIP.Astra.Host
