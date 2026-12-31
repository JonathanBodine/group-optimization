import GeneralDeltaChallenges.RolesSides
import GeneralDeltaIP.RolesOrder.Results

/-! # Cancellation of the two jumps at consecutive positions -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Roles

open Finset Function Filter
open scoped Classical

open Relations Border Timed Sample GroupOptimization.GeneralDeltaIP.Alignment
open GroupOptimization.GeneralDeltaIP.Cross

variable {I J K X Y R C S T V W : Type} {a b k m n r s t h d l : ℕ}

variable {A : Study X h k} {P : Model A}

private theorem middle (ord : SideOrder) (dir : Directions) (obs : observes A P)
    {b : Bool} {i j c : Role A} (pair : consecutive P b i j)
    (w : Role A) (aw : aligned P i w) (close : near w c) :
    (toward P b i c ∧ (near j c ∨ toward P b j c)) ∨
      ((near i c ∨ toward P (!b) i c) ∧ toward P (!b) j c) := by
  obtain ⟨_,nr,small,_⟩ := equivalences (A := A)
  have transfer (d : Bool) (u : Role A) : toward P d u w → toward P d u c :=
    ((ord obs d).2.2.2 u w u c (nr.refl _) close).mp
  have split (u : Role A) (hu : aligned P u w) :
      same u w ∨ toward P b u w ∨ toward P (!b) u w := by
    have h := dir obs u w hu
    cases b
    · exact h
    exact h.imp_right Or.symm
  by_cases lt : toward P b i w
  · refine Or.inl ⟨transfer _ _ lt,?_⟩
    rcases split j (Eq.trans (Eq.symm pair.1) aw) with eq|later|earlier
    · exact Or.inl (nr.trans (small _ _ eq) close)
    · exact Or.inr (transfer _ _ later)
    exact (pair.2.2 w aw lt (((ord obs b).1 w j).mpr earlier)).elim
  right
  have rev := ((ord obs b).1 i j).mp pair.2.1
  rcases split i aw with eq|earlier|later
  · have ne := nr.trans (small _ _ eq) close
    exact ⟨Or.inl ne,((ord obs (!b)).2.2.2 j i j c (nr.refl _) ne).mp rev⟩
  · exact (lt earlier).elim
  exact ⟨Or.inr (transfer _ _ later),
    transfer _ _ ((ord obs (!b)).2.2.1 j i w rev later)⟩

theorem cancelOf (ord : SideOrder) (dir : Directions) (rd : Readings) : Cancel := by
  intro X h k A P obs loc b i j pair c
  have eq : (outer P).jump i c = (outer P).jump j c := congrFun pair.1 c
  have sameHit : hits P i c ↔ hits P j c := by rw [(hit obs _ _).1,(hit obs _ _).1,eq]
  have result (d : Bool) : seen P i c d + seen P j c d = P.lower i c + P.lower j c := by
    cases d
    · exact (by decide : ∀ x y z t : ZMod 2, x+y = z+t → x+z = y+t) _ _ _ _ eq
    rfl
  by_cases hc : hits P i c
  · have h' := sameHit.mp hc
    have point (u : Role A) (d : Bool) (h : hits P u c) (p : near u c ∨ toward P d u c) :
        reading P.inner u c (face P u d) = seen P u c d :=
      p.elim (fun n ↦ (rd obs u c).2.1 (((hit obs u c).2 n).mp h) d)
        (fun a ↦ (rd obs u c).2.2 h d a _)
    obtain ⟨w,al,ne⟩ : ∃ w, aligned P i w ∧ near w c := by
      rcases ((classify obs loc i c).2.mp hc) with a|a
      · exact ⟨c,a,equivalences.2.1.refl _⟩
      exact ⟨_,a,equivalences.2.1.symm (equivalences.2.2.2 c 1)⟩
    rcases middle ord dir obs pair w al ne with ⟨earlier,late⟩|⟨early,later⟩
    · rw [(rd obs _ _).2.2 hc b earlier,point _ _ h' late,result]
    rw [point _ _ hc early,(rd obs _ _).2.2 h' _ later,result]
  rw [(rd obs i c).1 hc _ true,(rd obs j c).1 (mt sameHit.mpr hc) _ true,result]

end GroupOptimization.GeneralDeltaIP.Roles
