import TrimodularIP.RepresentativeCode.Recorded

/-! # Naming coordinates that agree on a rational kernel -/

set_option autoImplicit false
noncomputable section

namespace GroupOptimization.TrimodularIP.RepresentativeCode

open Matrix Finset Circuits Representatives Polyhedra IP GroupConstrainedIP GroupSFM GroupSFM.Machine
open scoped Classical

variable {m n p : ℕ} {M : Mat ℤ m n}

variable {A : Mat ℚ m n}

theorem project_fix {x : Fin n → ℚ} (hx : A *ᵥ x = 0) :
    Resign.project A *ᵥ x = x := by
  unfold Resign.project
  rw [sub_mulVec,one_mulVec,← mulVec_mulVec,(Resign.reduced_eq A x).mpr hx,mulVec_zero,sub_zero]

def sameRow (A : Mat ℚ m n) (i j : Fin n) :=
  ∀ k, Resign.project A i k = Resign.project A j k

theorem matched (A : Mat ℚ m n) (i : Fin n) : ∃ j, sameRow A i j := ⟨i,fun _ ↦ rfl⟩

def names (A : Mat ℚ m n) (i : Fin n) := Machine.pick (matched A i)

theorem names_iff (A : Mat ℚ m n) (i j : Fin n) :
    names A i = names A j ↔ ∀ x, A *ᵥ x = 0 → x i = x j := by
  have h (l : Fin n) : Resign.project A l = Resign.project A (names A l) :=
    funext (Machine.pick_spec (matched A l))
  constructor
  · intro he x hx
    rw [← project_fix hx]
    change Resign.project A i ⬝ᵥ x = Resign.project A j ⬝ᵥ x
    rw [h i,h j,he]
  intro he
  have e : Resign.project A i = Resign.project A j :=
    funext fun k ↦ he _ (Resign.lands A k)
  exact le_antisymm (Machine.le_pick (matched A j) (fun k ↦ congrFun (e.symm.trans (h i)) k))
    (Machine.le_pick (matched A i) (fun k ↦ congrFun (e.trans (h j)) k))

theorem namesCode {Ω : Type*} {E : Env Ω} {m n : Ω → ℕ} {A : ∀ u, Mat ℚ (m u) (n u)}
    (ha : SP E (fun u ↦ .mat (A u))) (hn : SP E (fun u ↦ .idx (n u))) :
    SP E (fun u ↦ .indices fun i ↦ (names (A u) i).val) := by
  have hp := Resign.projectProgram ha hn
  refine hn.vec fun D l hi ↦ (hn.pull l).selectIndex
    (R := fun (u : Steps n) j ↦ sameRow (A u.1) u.2 j) (fun u ↦ matched (A u.1) u.2) ?_
  intro F r hj
  have x := ((hp.pull l).line hi).pull r
  have y := (hp.pull (r.trans l)).line hj
  exact (x.len.all (R := fun u k ↦ Resign.project (A u.1.1) u.1.2 k =
      Resign.project (A u.1.1) u.2 k)
    fun _ s hk ↦ (((x.pull s).entry hk).eqQ ((y.pull s).entry hk))).iff fun _ ↦ Iff.rfl

end GroupOptimization.TrimodularIP.RepresentativeCode
