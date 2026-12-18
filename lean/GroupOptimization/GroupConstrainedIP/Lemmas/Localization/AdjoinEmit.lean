import GroupOptimization.GroupConstrainedIP.Lemmas.Localization.AdjoinBuild

noncomputable section
namespace GroupOptimization.GroupConstrainedIP.Localization
open Polyhedra Matrix IP GroupSFM GroupSFM.Machine LP Circuits Certificates
open scoped Classical
variable {p n D : ℕ} {F : Mat ℤ p n} {a b : Vec ℤ p} {l u : Option ℤ}

universe v
variable {Ω : Type v} {E : Env Ω} {k r m : Ω → ℕ}
    {M : ∀ i, Mat ℤ (r i) (k i)} {W : ∀ i, Fractions (k i)} {T : Ω → Fractions 1}
    {d h : ∀ i, Vec ℤ (r i)} {f j : Ω → Option ℤ} {s : LPSolver}

theorem splitProgram {X : ∀ i, Fractions (k i+1)} {z : Ω → Bool}
    (hn : SP E (fun i ↦ .idx (k i))) (hz : SP E (fun i ↦ .bit (z i)))
    (hx : SP E (fun i ↦ .fractions (X i))) :
    SP E (fun i ↦ display (z i) (X i)) := by
  apply (Run.yes E).both
  apply hz.both
  refine Run.both (Run.both (P := fun _ _ ↦ True) (Q := fun _ _ ↦ True) ?_ ?_) (Run.both (P := fun _ _ ↦ True) (Q := fun _ _ ↦ True) ?_ ?_)
  · exact hn.vec fun D l hi ↦ (hx.fst.pull l).get (i := fun i ↦ i.2.castSucc) hi
  · exact hn.vec fun D l hi ↦ (hx.snd.pull l).get (i := fun i ↦ i.2.castSucc) hi
  · exact (Run.one E).vec fun D l _ ↦ (hx.fst.get (i := fun i ↦ Fin.last (k i)) hn).pull l
  exact (Run.one E).vec fun D l _ ↦ (hx.snd.get (i := fun i ↦ Fin.last (k i)) hn).pull l

end GroupOptimization.GroupConstrainedIP.Localization
