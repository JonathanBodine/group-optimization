import GeneralDeltaIP.FlowGap.Home

/-! # Testing the target mark at the uncolored optimum -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Flow.Tables

open Finset Matrix
open scoped Classical

open FlowPrivate Terminals ResiduePatterns GroupSFM GroupSFM.Machine GroupConstrainedIP
open TrimodularIP.Margin Certificates

variable {G : Type} [AddCommGroup G] {g r : ℕ} {e : Fin g ≃ G}
  {Ω : Type} {src : Ω → Value} {E : Env Ω} {s n : Ω → ℕ} {a : Ω → G}
  {T : ∀ i, Fin (s i) → Menu G} {A : ∀ i, Fin (s i) → Path (n i)}
  {x y : ∀ i, Pick (T i)} {d : ∀ i, Fin (n i) → ℤ}
  {q : ∀ i, Quote (n i) (s i)} {J : Ω → Instance G}

theorem afterTie (marks : MarkPrice) (gap : GapPrice r e)
    (seed : Binary src (fun _ ↦ Seed.seed true)) (arg : Binary src (fun i ↦ (J i).input e))
    (valid : ∀ i, Valid (J i).A (J i).T r)
    (hq : ∀ i, Quoted (J i).A (J i).T (total (J i).A (J i).T (J i).x) (J i).x (J i).q)
    (sep : ∀ i, Separated (J i).A (J i).T (total (J i).A (J i).T (J i).x) (J i).x) :
    Procedure src (fun i ↦ Fixed.good (J i).A (J i).T
      (total (J i).A (J i).T (J i).x) (J i).a) := by
  have sets := Binary.map seed arg fun _ h ↦ homeCode (J := J) h
  obtain ⟨yes,y,out,h⟩ := marks e (target := fun i ↦ (J i).a) (T := fun i ↦ (J i).T)
    (M := fun i ↦ (J i).home) (bitData_iff.mpr seed) (bitData_iff.mpr arg.snd.snd.snd)
    (bitData_iff.mpr arg.fst.snd) (bitData_iff.mpr sets) (fun i ↦ (valid i).nonempty)
  have data := bitData_iff.mp out
  refine Procedure.branch (C := yes) data.fst ?_ ?_
  · refine (data.pull Subtype.val).result fun i ↦ ⟨yes i.1,y i.1,rfl,?_⟩
    obtain ⟨m,a⟩ := (h i.1).1 i.2
    have win := home_opt (hq i.1) m a
    exact ⟨fun _ ↦ win.1 trivial,fun z b u ↦ ⟨i.2,(win.2 z b u).2⟩⟩
  let U := {i // ¬ yes i}
  have ok (i : U) : (J i.1).Ready r := by
    refine ⟨valid i.1,hq i.1,gap_of_no_home (hq i.1) (sep i.1) ?_⟩
    exact fun z hz ha ↦ i.2 ((h i.1).2 z hz ha).1
  obtain ⟨p,z,b,c⟩ := gap (J := fun i : U ↦ J i.1) (bitData_iff.mpr (seed.pull Subtype.val))
    (bitData_iff.mpr (arg.pull Subtype.val)) ok
  exact (bitData_iff.mp b).result fun i ↦ ⟨p i,z i,rfl,c i⟩

end GroupOptimization.GeneralDeltaIP.Flow.Tables
