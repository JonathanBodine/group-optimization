import GeneralDeltaChallenges.AstraThree
import GeneralDeltaIP.AstraThree.Algorithm
import GeneralDeltaIP.AstraThree.Components
import GeneralDeltaIP.AstraThree.Trace
import GeneralDeltaIP.AstraThree.Short

/-! # Theorem 11.3. Transfer back to the original physical labels. -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Astra.Three

open Matrix Polyhedra IP GroupConstrainedIP GroupSFM GroupSFM.Machine
open scoped Classical

open Finset Module Function Binary PortMinor Terminals Systems
open Paper.S6.Arity.Local Paper.S6.Arity.Local.Splice

variable {n : ℕ} (F : Frame n)

variable (R : Result F) {s : ℕ} (e : Fin (verts F).card ⊕ Fresh R.net ≃ Fin s)

theorem empty : native (fixed (panel F) R.net e) = (0 : Matrix (Fin s) Empty ℚ) := by
  ext i j; exact j.elim

theorem describes (h : Coupled F) (r : LocalData F R) :
    Region.Describes (family F R e) (listing F R e) := by
  refine ⟨good_all (A := panel F) r.exactBlock,
    fun x ↦ simple_all (ready F h) r.exactBlock (.inl x),?_,?_⟩
  · rintro i ⟨b,j⟩
    fin_cases j
    · rfl
    · rfl
    exact (Int.cast_add _ _).symm
  rw [← empty F R e]
  exact Splice.full (ready F h) r.exactBlock

theorem recover (h : Coupled F) (r : LocalData F R)
    (f : Label F R ≃ Physical (width F) Empty) (hf : ⇑f = physical R.net) :
    Display.space ((expanded (family F R e) (0 : Matrix (Fin s) Empty ℚ)).submatrix
      id ((f.trans (numbering F h)).symm)) = F.space := by
  have rows := same_rows (A := panel F) (R := R.net) (e := e) f r.exactBlock hf
  rw [← empty F R e,← original_space F h,relabel (panel F).matrix,← rows,← relabel]
  rfl

theorem finish (h : Coupled F) (r : LocalData F R) :
    ∃ d : Fin n ≃ Label F R,
      ∀ {s : ℕ} (e : Fin (verts F).card ⊕ Fresh R.net ≃ Fin s), Done F R e d := by
  obtain ⟨f,hf⟩ := physical_equiv (A := panel F) (R := R.net) r.exactBlock
  refine ⟨(f.trans (numbering F h)).symm,?_⟩
  intro s e
  have a := describes F R e h r
  have rows := recover F R e h r f hf
  refine ⟨?_,Splice.distinct (ready F h) r.exactBlock,a,integralTU _ a.good,rows,?_,Region.each a⟩
  · change pos F ∘ f = _
    rw [hf]
  intro z
  rw [Splice.annihilator,rows,mem_dual]

theorem threeTerminals : ThreeTerminals := by
  refine ⟨Paper.S6.Charts.both,traces,singleTrace,?_⟩
  intro Ω n F h
  obtain ⟨R,program,ok⟩ := algorithm h
  exact ⟨R,program,fun i ↦ ⟨ok i,finish _ _ (h i) (ok i)⟩⟩

end GroupOptimization.GeneralDeltaIP.Astra.Three
