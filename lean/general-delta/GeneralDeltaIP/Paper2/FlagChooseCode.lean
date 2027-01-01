import GeneralDeltaIP.Paper2.FlagOptionCode

/-! # Testing and selecting minimal positive pivots -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Paper.S2.ShortFlag

open Matrix Module Saturation Cap GroupConstrainedIP Finset Polyhedra
open GroupSFM GroupSFM.Machine OddPivot
open scoped Classical

variable {Ω : Type} {E : Env Ω} {h k r n : Ω → ℕ}
    {X Y : ∀ u, Submodule ℚ (Fin (n u) → ℚ)}
    {H : ∀ u, Matrix (Fin (h u)) (Fin (n u)) ℤ}
    {K : ∀ u, Matrix (Fin (k u)) (Fin (n u)) ℤ}
    {C : ∀ u, Chart (X u) (h u)}
    {F : ∀ u, Frame (X u) (Y u) (h u) (k u) (r u)}

variable {D : ℕ} {j : ∀ u, Fin (r u)}
    {x y : ∀ u, Fin (n u) → ℚ} {i : ∀ u, Fin (OptionCount (h u) (r u) D)}

theorem leads_code (d : SP E (fun u ↦ (F u).data)) (loc : SP E (fun u ↦ .idx (j u).val))
    (v : SP E (fun u ↦ .rats (x u))) :
    SP E (fun u ↦ .bit (decide ((F u).Leads (j u) (x u)))) := by
  have c := coord_code d v
  have z := c.len.all (R := fun u a ↦ a < j u → (F u).coord (x u) a = 0) fun G l a ↦
    (a.lt (loc.pull l)).imp (((c.pull l).entry a).eqQ (Run.zeroQ G))
  exact (z.conj ((Run.zeroQ E).ltQ (c.entry loc))).iff fun _ ↦ Iff.rfl

def Below {n} (value : ℚ) (y : Fin n → ℚ) := ∃ t, |value| ≤ |y t|

theorem below_code {a : Ω → ℚ} (v : SP E (fun u ↦ .rat (a u))) (w : SP E (fun u ↦ .rats (y u))) :
    SP E (fun u ↦ .bit (decide (Below (a u) (y u)))) := by
  have m := w.len.any (R := fun u t ↦ |a u| ≤ |y u t|) fun _ g t ↦
    (v.absQ.pull g).leQ (((w.pull g).entry t).absQ)
  exact m.iff fun _ ↦ Iff.rfl

def Within {n} (x y : Fin n → ℚ) := ∀ i, ∃ t, |x i| ≤ |y t|

theorem within_code (v : SP E (fun u ↦ .rats (x u))) (w : SP E (fun u ↦ .rats (y u))) :
    SP E (fun u ↦ .bit (decide (Within (x u) (y u)))) := by
  have m := v.len.all (R := fun u i ↦ Below (x u i) (y u)) fun _ l i ↦
    below_code ((v.pull l).entry i) (w.pull l)
  exact m.iff fun u ↦ Iff.rfl

theorem better_code (d : SP E (fun u ↦ (F u).data)) (loc : SP E (fun u ↦ .idx (j u).val))
    (v : SP E (fun u ↦ .rats (x u))) (w : SP E (fun u ↦ .rats (y u))) :
    SP E (fun u ↦ .bit (decide ((F u).Better (j u) (x u) (y u)))) := by
  have a := (coord_code d v).entry loc
  have c := (coord_code d w).entry loc
  have m := within_code v w
  exact ((a.leQ c).conj ((a.eqQ c).imp m)).iff fun _ ↦ Iff.rfl

theorem eligible_code (b : ∀ u, (F u).Bound D) (d : SP E (fun u ↦ (F u).data))
    (loc : SP E (fun u ↦ .idx (j u).val)) (v : SP E (fun u ↦ .rats ((F u).option D (i u)))) :
    SP E (fun u ↦ .bit (decide (Whole ((F u).option D (i u)) ∧
      (F u).Leads (j u) ((F u).option D (i u))))) := by
  have c := Run.const E D
  have width := (c.mul c).add ((d.snd.snd.fst.len.mul c).mul c)
  have z := whole_code width v (fun u ↦ Frame.bound_candidate
    (w := digits _ D (Graphic.Grid.row (i u))) (z := digits _ D (Graphic.Grid.col (i u)))
    (b u) (digit_bound _ _ _) (digit_bound _ _ _))
  exact z.conj (leads_code d loc v)

def Compare {n h k r} {X Y : Submodule ℚ (Fin n → ℚ)} (F : Frame X Y h k r)
    (j : Fin r) (x y : Fin n → ℚ) :=
  (Whole y ∧ F.Leads j y) → F.Better j x y

theorem compare_one (b : ∀ u, (F u).Bound D) (d : SP E (fun u ↦ (F u).data))
    (loc : SP E (fun u ↦ .idx (j u).val)) (v : SP E (fun u ↦ .rats (x u)))
    (key : SP E (fun u ↦ .idx (i u).val)) :
    SP E (fun u ↦ .bit (decide (Compare (F u) (j u) (x u) ((F u).option D (i u))))) := by
  have y := option_code (i := i) b d key
  have a := eligible_code (i := i) b d loc y
  have eq := better_code d loc v y
  exact (a.imp eq).iff fun _ ↦ Iff.rfl

def CompareAll {n h k r} {X Y : Submodule ℚ (Fin n → ℚ)} (F : Frame X Y h k r)
    (D : ℕ) (j : Fin r) (x : Fin n → ℚ) :=
  ∀ a, Compare F j x (F.option D a)

theorem compare_code (b : ∀ u, (F u).Bound D) (d : SP E (fun u ↦ (F u).data))
    (loc : SP E (fun u ↦ .idx (j u).val)) (v : SP E (fun u ↦ .rats (x u))) :
    SP E (fun u ↦ .bit (decide (CompareAll (F u) D (j u) (x u)))) := by
  refine ((option_count D d).all (R := fun u a ↦
    Compare (F u) (j u) (x u) ((F u).option D a)) ?_).iff fun _ ↦ Iff.rfl
  intro G l k
  exact compare_one (E := G) (F := fun u ↦ F u.1) (j := fun u ↦ j u.1)
    (i := fun u ↦ u.2) (fun u ↦ b u.1) (d.pull l) (loc.pull l) (v.pull l) k

theorem winner_test (b : ∀ u, (F u).Bound D) (d : SP E (fun u ↦ (F u).data))
    (loc : SP E (fun u ↦ .idx (j u).val)) (key : SP E (fun u ↦ .idx (i u).val)) :
    SP E (fun u ↦ .bit (decide ((F u).Wins D (j u) (i u)))) := by
  have x := option_code (i := i) b d key
  have good := eligible_code (i := i) b d loc x
  have rel := compare_code b d loc x
  exact (good.conj rel).iff fun _ ↦ Iff.rfl

theorem choice_code (b : ∀ u, (F u).Bound D) (d : SP E (fun u ↦ (F u).data)) :
    SP E (fun u ↦ .integerMatrix (Frame.U (b u))) := by
  refine d.snd.snd.fst.len.vec fun G l j ↦ ?_
  have arg := d.pull l
  have index := (option_count D arg).selectIndex
    (R := fun u ↦ (F u.1).Wins D u.2) (fun u ↦ Frame.exists_winner (b u.1) u.2)
    (fun K g t ↦ winner_test (E := K) (F := fun u ↦ F u.1.1)
      (j := fun u ↦ u.1.2) (i := fun u ↦ u.2)
      (fun u ↦ b u.1.1) (arg.pull g) (j.pull g) t)
  have out := option_code (E := G) (i := fun u ↦ Frame.winner (b u.1) u.2)
    (F := fun u ↦ F u.1) (fun u ↦ b u.1) arg index
  exact out.congr fun u ↦ congrArg Value.rats (Frame.cast_U (b u.1) u.2).symm

end GroupOptimization.GeneralDeltaIP.Paper.S2.ShortFlag
