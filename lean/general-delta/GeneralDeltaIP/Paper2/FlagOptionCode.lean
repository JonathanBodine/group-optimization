import GeneralDeltaIP.Paper2.FlagDigitsCode

/-! # Evaluating the coordinates and candidate vectors -/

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

theorem rowSum {T : ∀ u, Matrix (Fin (h u)) (Fin (n u)) ℚ}
    {x : ∀ u, Fin (h u) → ℚ} (len : SP E (fun u ↦ .idx (n u)))
    (rows : SP E (fun u ↦ .mat (T u))) (v : SP E (fun u ↦ .rats (x u))) :
    SP E (fun u ↦ .rats (x u ᵥ* (T u))) :=
  ((rows.transposed len).mulVec v).congr fun _ ↦ by rw [mulVec_transpose]

theorem read_at {x : ∀ u, Fin (n u) → ℚ} {I : ∀ u, Fin (h u) → Fin (n u)}
    (v : SP E (fun u ↦ .rats (x u))) (keys : SP E (fun u ↦ indices (I u))) :
    SP E (fun u ↦ .rats (x u ∘ I u)) := by
  refine keys.len.vector fun _ l i ↦ ?_
  exact (v.pull l).entry (j := fun u : Steps h ↦ I u.1 u.2)
    ((keys.pull l).get (i := fun u ↦ u.2) i)

theorem coord_code {x : ∀ u, Fin (n u) → ℚ} (d : SP E (fun u ↦ (F u).data))
    (v : SP E (fun u ↦ .rats (x u))) :
    SP E (fun u ↦ .rats ((F u).coord (x u))) := by
  have a := d.snd.fst
  have g := rowSum d.fst a.snd (read_at (I := fun u ↦ (F u).A.I) v a.fst)
  have x0 := read_at (I := fun u ↦ (F u).col) v d.snd.snd.fst
  have y0 := read_at (I := fun u ↦ (F u).col) g d.snd.snd.fst
  refine x0.len.vector fun _ l i ↦ ?_
  exact ((x0.pull l).entry i).subQ ((y0.pull l).entry i)

variable {D : ℕ}

theorem candidate_code {w : ∀ u, Fin (h u) → ℤ} {z : ∀ u, Fin (r u) → ℤ}
    (b : ∀ u, (F u).Bound D)
    (d : SP E (fun u ↦ (F u).data))
    (c : SP E (fun u ↦ .integerVector (w u))) (hw : ∀ u, Counts (w u) D)
    (e : SP E (fun u ↦ .integerVector (z u))) :
    SP E (fun u ↦ .rats ((F u).candidate (w u) (z u))) := by
  have a : SP E (fun u ↦ .rats ((F u).A.lift (w u))) :=
    rowSum (x := fun u ↦ intVec ℚ (w u)) d.fst d.snd.fst.snd c
  have p := read_at (I := fun u ↦ (F u).col) a d.snd.snd.fst
  have inc : SP E (fun u ↦ .rats ((F u).increment (w u) (z u))) := by
    refine p.len.vector fun G l j ↦ ?_
    have x := (p.pull l).entry j
    have fl := floor_code (Run.const G (D*D)) x (fun u ↦
      Frame.left_bound (b u.1) (hw u.1) ((F u.1).col u.2))
    exact ((e.pull l).entry j).subQ (x.subQ fl)
  have y := rowSum d.fst d.snd.snd.snd inc
  refine d.fst.vector fun _ l j ↦ ?_
  exact ((a.pull l).entry j).addQ ((y.pull l).entry j)

theorem option_count (D : ℕ) (d : SP E (fun u ↦ (F u).data)) :
    SP E (fun u ↦ .idx (OptionCount (h u) (r u) D)) :=
  (PathSlots.power D (d.snd.fst.fst.len.add (.one E))).mul
    (PathSlots.power D (d.snd.snd.fst.len.add (.one E)))

theorem option_code {i : ∀ u, Fin (OptionCount (h u) (r u) D)}
    (b : ∀ u, (F u).Bound D) (d : SP E (fun u ↦ (F u).data))
    (key : SP E (fun u ↦ .idx (i u).val)) :
    SP E (fun u ↦ .rats ((F u).option D (i u))) := by
  have a := d.snd.fst.fst.len
  have c := d.snd.snd.fst.len
  have l := PathSlots.power D (a.add (.one E))
  have m := PathSlots.power D (c.add (.one E))
  have x := digits_code D a (i := fun u ↦ Graphic.Grid.row (i u)) (l.gridRow m key)
  have y := digits_code D c (i := fun u ↦ Graphic.Grid.col (i u)) (m.unpackVertex l key)
  exact candidate_code b d x (fun _ ↦ digit_bound _ _ _) y

end GroupOptimization.GeneralDeltaIP.Paper.S2.ShortFlag
