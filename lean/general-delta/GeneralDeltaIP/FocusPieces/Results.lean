import GeneralDeltaChallenges.FocusList
import GeneralDeltaIP.DeviceWords.Basic
import GeneralDeltaIP.BlockTable.Indicators

/-! # Restricting a cell model to the dual of the supported sections -/

namespace GroupOptimization.GeneralDeltaIP.Focus

open Relations Binary Block
open scoped Classical

theorem pieceMembership : PieceMembership := by
  intro E C _ _ W p x
  refine ⟨fun hx c ↦ hx {c},?_⟩
  intro localMem B
  have mem := Table.on_union (T := B.toFinset) (x := x) (p := p) (U := W)
    (fun c ↦ localMem c.val)
  simpa [region] using mem

variable {E C : Type} {W : Space E} {p : E → C}

theorem pieces_le (W : Space E) (p : E → C) : pieces W p ≤ W := by
  intro x hx
  simpa using hx Set.univ

theorem pieces_independent (W : Space E) (p : E → C) : Clique.Independent (pieces W p) p := by
  intro A x hx B
  have eq : (p ⁻¹' B).indicator ((p ⁻¹' A).indicator x) = (p ⁻¹' (B ∩ A)).indicator x := by
    funext i
    by_cases hi : p i ∈ B <;> simp [Set.indicator,hi]
  rw [eq]
  exact hx _

theorem independent_dual [Fintype E] (ind : Clique.Independent W p) :
    Clique.Independent (dual W) p := by
  intro B x hx
  refine mem_dual.mpr fun y hy ↦ ?_
  rw [Device.Words.dot]
  exact mem_dual.mp hx _ (ind B y hy)

theorem canonicalModel : CanonicalModel := by
  rintro E C _ _ W p ⟨V,inst,B,g,eq,cells⟩
  have lower : dual W ≤ B := eq.le.trans inf_le_left
  have sub : dual B ≤ W := (dual_antitone lower).trans_eq (dual_dual W)
  have inside : dual B ≤ pieces W p :=
    fun _ hx A ↦ sub (independent_dual (p := p) cells.1 A _ hx)
  have upper : dual (pieces W p) ≤ B := (dual_antitone inside).trans_eq (dual_dual B)
  refine ⟨V,inst,g,?_,independent_dual (pieces_independent W p),?_,?_⟩
  · exact le_antisymm (le_inf (dual_antitone (pieces_le W p)) (eq.le.trans inf_le_right))
      ((inf_le_inf upper le_rfl).trans_eq eq.symm)
  · exact fun x hx ↦ cells.2.1 x (upper hx)
  intro c
  obtain ⟨S,size,ok⟩ := cells.2.2 c
  exact ⟨S,size,fun x hx ↦ ok x (upper hx)⟩

end GroupOptimization.GeneralDeltaIP.Focus
