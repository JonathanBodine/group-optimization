import GeneralDeltaChallenges.InterpolationMinimal
import GeneralDeltaIP.InterpolationPrepare.Results
import GeneralDeltaIP.InterpolationWitness.Results
import GeneralDeltaIP.InterpolationChoice.Results
import GeneralDeltaIP.InterpolationUndo.Results

/-! # Preserving the forbidden submatrix while undoing pivots -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Interpolation

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Block PairRepair

variable {I J E M L : Type} {A B C O K : Set I} {D R S T : Set J}
    {x y z : Bits I} {m n k r s t b : ℕ} {f g : J → Bits I} {U V W : Space I}

theorem undo_basis : Undo := undo_of_move makeUndo

theorem undoTest_of_save (save : SaveWitness) : UndoTest := by
  intro I J _ _ W Y D R k v minimal base S sub C X u p hx large prep
  obtain ⟨i,j,B,L,w,mv⟩ := undo_basis W v D R X (2^k*4) base minimal.start
    (hx.trans Set.sdiff_subset) large
  obtain ⟨V,rank,fit⟩ := (costFull _ _ _).mpr (minimal.earlier B mv.middle w mv.base)
  let f := Y ∘ v
  let g := Y ∘ w
  let t := u + (f i + f j)
  have same (l) (hl : l ∈ L) : g l - t = f l - u := by
    simp only [g,t,f,Function.comp_apply,mv.common l hl,map_add]
    abel
  have err : petals g L t p := by
    constructor
    · intro l hl
      rw [same l hl]
      exact prep.errors.1 l (mv.sub hl)
    intro l hl a ha diff
    rw [same l hl, same a ha]
    exact prep.errors.2 l (mv.sub hl) a (mv.sub ha) diff
  obtain ⟨e,mem,num⟩ := commonError g L t p k V err prep.width rank
    (fit.restrict (mv.retained.trans mv.keeps)) mv.many
  obtain ⟨h,nonexpand,fixes,hi,hj⟩ := save f S C X u p prep (by unfold steps at large; omega)
    i mv.left j mv.right e num
  have keep : S ⊆ D \ {i,j} := by
    intro l hl
    refine ⟨sub hl,?_⟩
    rintro (rfl | eq)
    · exact (hx mv.left).2 hl
    exact (hx mv.right).2 (eq ▸ hl)
  refine ⟨V.map h,(Submodule.finrank_map_le _ _).trans rank,
    shiftCost f g S C V h nonexpand fixes ?_ (fit.restrict (keep.trans mv.keeps))⟩
  have submem : Submodule.span (ZMod 2) {v i,v j} ≤ (V.map h).comap (h.comp Y) := by
    apply Submodule.span_le.mpr
    rintro z (rfl | eq)
    · exact ⟨e,mem,hi.symm⟩
    change z = v j at eq
    subst z
    exact ⟨e,mem,hj.symm⟩
  intro l hl
  change h (Y (w l) - Y (v l)) ∈ V.map h
  rw [← map_sub]
  exact submem (mv.change l (keep hl))

end GroupOptimization.GeneralDeltaIP.Interpolation
