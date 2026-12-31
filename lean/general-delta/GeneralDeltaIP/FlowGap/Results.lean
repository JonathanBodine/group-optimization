import GeneralDeltaIP.FlowGap.Scalar

/-! # Two uncolored solves and the positive-gap reduction -/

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

theorem bridge (glue : FlowGlue) (marks : MarkPrice) (gap : GapPrice r e)
    (seed : Binary src (fun _ ↦ Seed.seed true))
    (target : Binary src (fun i ↦ .groupIndex e (a i)))
    (path : Binary src (fun i ↦ paths (A i))) (menu : Binary src (fun i ↦ menus (T i) e))
    (dem : Binary src (fun i ↦ .integerVector (d i))) (ok : ∀ i, Valid (A i) (T i) r) :
    Procedure src (fun i ↦ Fixed.good (A i) (T i) (d i) (a i)) := by
  obtain ⟨_,x,u,raw,h⟩ := scalar glue seed path menu dem ok
  have prices := Binary.map seed (menu.pair raw.fst.snd) fun _ z ↦
    tiltCode (T := T) (x := x) z.fst z.snd
  have val (i) := tilted_valid (x i) (ok i)
  obtain ⟨yes,y,q,out,k⟩ := scalar glue seed path prices dem val
  let K i := batch (T := T i) (A i) (x i) (y i) (q i) (a i)
  have arg : Binary src (fun i ↦ (K i).input e) :=
    (path.pair prices).pair (out.fst.snd.pair (out.snd.pair target))
  refine Procedure.branch (C := yes) out.fst.fst ?_ ?_
  · let U := {i // yes i}
    have yq (i : U) := (k i.1).1 i.2
    have xq (i : U) := (h i.1).1 ((h i.1).2 (y i.1) (yq i).feasible)
    have both (i : U) := live (a i.1) (xq i) (yq i)
    have sol := afterTie (J := fun i : U ↦ K i.1) marks gap
      (seed.pull Subtype.val) (arg.pull Subtype.val) (fun i ↦ val i.1)
      (fun i ↦ (both i).1) (fun i ↦ (both i).2)
    apply sol.mono
    intro i v eq
    obtain ⟨yes,z,hv,hz⟩ := eq
    refine ⟨yes,z,hv,(tiltSeparates _ _ _ _ _ _ _ (xq i) (yq i)).2 _ _ _ ?_⟩
    have eqd : total (K i.1).A (K i.1).T (K i.1).x = d i.1 := (yq i).feasible
    rw [eqd] at hz
    exact hz
  refine (out.fst.pull Subtype.val).result fun i ↦ ⟨yes i.1,y i.1,rfl,?_,?_⟩
  · exact fun hy ↦ (i.2 hy).elim
  exact fun z hz _ ↦ (i.2 ((k i.1).2 z hz)).elim

theorem fromGap : FromGap := by
  intro glue marks r G _ g e gap Ω src n s a A T d seed target path menu dem ok
  have sol := bridge (T := T) (A := A) (a := a) glue marks gap
    (bitData_iff.mp seed) (bitData_iff.mp target) (bitData_iff.mp path)
    (bitData_iff.mp menu) (bitData_iff.mp dem) ok
  obtain ⟨_,out,best⟩ := Procedure.iff_binary.mp sol
  choose yes y prop using best
  exact ⟨yes,y,bitData_iff.mpr (out.congr fun i ↦ (prop i).1.symm),fun i ↦ (prop i).2⟩

end GroupOptimization.GeneralDeltaIP.Flow.Tables
