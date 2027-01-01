import GeneralDeltaIP.Paper2.FlagEquations
import GeneralDeltaIP.DisplayRational.Results
import TrimodularIP.SearchCode.Grid
import GeneralDeltaIP.StepCode.Input

/-! # Computing just the compatible rational rows and their locations -/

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

def Frame.data {h k r n} {X Y : Submodule ℚ (Fin n → ℚ)} (F : Frame X Y h k r) : Value :=
  .pair (.idx n) (.pair (.pair (indices F.A.I) (.mat F.A.A)) (.pair (indices F.col) (.mat F.T)))

theorem pins_code (cols : SP E (fun u ↦ .idx (n u)))
    (keys : SP E (fun u ↦ indices (C u).I)) :
    SP E (fun u ↦ .mask (C u).pins) := by
  refine cols.mask fun _ l i ↦ ?_
  have v := keys.pull l
  refine (v.len.any (R := fun u j ↦ (C u.1).I j = u.2) ?_).iff fun u ↦
    ((C u.1).mem_pins _).symm
  intro _ g j
  exact (((v.pull g).get (i := fun u ↦ u.2) j).eq (i.pull g)).iff fun _ ↦ Fin.val_inj

theorem frame_code (a : ∀ u, Presents (H u) (X u)) (b : ∀ u, Presents (K u) (Y u))
    (sub : ∀ u, X u ≤ Y u) (cols : SP E (fun u ↦ .idx (n u)))
    (src : SP E (fun u ↦ .integerMatrix (H u))) (dst : SP E (fun u ↦ .integerMatrix (K u))) :
    SP E (fun u ↦ ((Chart.start (a u)).build (b u) (sub u)).data) := by
  let A := fun u ↦ Chart.start (a u)
  let B := fun u ↦ (A u).second (b u)
  have s : SP E (fun u ↦ .mat (overQ (H u))) := src
  have t : SP E (fun u ↦ .mat (overQ (K u))) := dst
  have st := s.transposed cols
  have tt := t.transposed cols
  have ka : SP E (fun u ↦ indices (A u).I) :=
    st.greedyOrder st.len.empty (fun u ↦ Normal.rank (a u).1)
  have mask := pins_code (C := A) cols ka
  have kb : SP E (fun u ↦ indices (B u).I) :=
    tt.greedyOrder mask (fun u ↦ Normal.rank (b u).1)
  have ma : SP E (fun u ↦ .mat (A u).A) :=
    chartCode ka cols src (fun u ↦ (Normal.unit (a u).1).ne_zero)
  have mb : SP E (fun u ↦ .mat (B u).A) :=
    chartCode kb cols dst (fun u ↦ (A u).extend_ok (b u))
  have rest : SP E (fun u ↦ .mask ((A u).rest (b u))) := by
    refine kb.len.mask fun _ l i ↦ ?_
    have loc := (kb.pull l).get (i := fun u ↦ u.2) i
    have mem := (mask.pull l).mem (i := fun u : Steps k ↦ (B u.1).I u.2) loc
    exact mem.not.congr fun _ ↦ by simp [Chart.rest,B]
  let L := fun u ↦ (A u).build (b u) (sub u)
  have sel : SP E (fun u ↦ indices (L u).J) :=
    rest.orderedIndices (fun u ↦ (A u).card_rest (b u) (sub u))
  have loc : SP E (fun u ↦ indices (L u).col) := by
    refine sel.len.vec fun _ l i ↦ ?_
    have j := (sel.pull l).get (i := fun u ↦ u.2) i
    exact (kb.pull l).get (i := fun u ↦ (L u.1).J u.2) j
  exact cols.both ((ka.both ma).both (loc.both (mb.pickRows (R := fun u ↦ (L u).J) sel)))

end GroupOptimization.GeneralDeltaIP.Paper.S2.ShortFlag
