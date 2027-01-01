import GeneralDeltaIP.AstraPacking.Books
import GeneralDeltaIP.AstraPacking.GraphicBooks
import GeneralDeltaIP.AstraPacking.MatrixBooks

/-! # Combining the three types of central bag -/

noncomputable section
namespace GroupOptimization.GeneralDeltaIP.AstraPacking.Word
open Matrix Finset Gain
open scoped Classical

variable {N h n e b l : ℕ} {G : Type} [AddCommGroup G]
  {T : Matrix (Fin h) (Fin N) ℤ}
open Packing Assembly StarRefinement

variable {I : Type} [Fintype I] {a J K : ℕ} {S : Set G}
  {P : Book I a G} {d : Display a}

theorem Book.Rule.weaken (h : P.Rule d J S) (le : K ≤ J) : P.Rule d K S := by
  intro z τ ker requests
  apply h z τ ker
  intro i
  obtain ⟨s,b,allow,E,inst,U,x,y,size,rest⟩ := requests i
  exact ⟨s,b,allow,E,inst,U,x,y,size.trans le,rest⟩

def AllBooks : Prop :=
  ∀ q : ℕ, ∃ J : ℕ, ∀ L : ℕ, ∃ b : ℕ,
    ∀ {G : Type} [AddCommGroup G] [Fintype G], Fintype.card G ≤ q →
    ∀ (S : Set G) (H : AddSubgroup G), ContainsGroups S H →
    ∀ {I : Type} [Fintype I] {a : ℕ} (P : Book I a G) (d : Display a),
      P.Shape d → P.Rule d J S → P.Estimate d H L b

theorem allBooks (cographic : CographicBooks) : AllBooks := by
  intro q
  obtain ⟨J,g⟩ := graphicBooks q
  obtain ⟨K,c⟩ := cographic q
  obtain ⟨M,m⟩ := matrixBooks q
  refine ⟨max (max J K) M, fun L ↦ ?_⟩
  obtain ⟨x,gx⟩ := g L
  obtain ⟨y,cy⟩ := c L
  obtain ⟨z,mz⟩ := m L
  refine ⟨max (max x y) z, ?_⟩
  intro G _ _ card S H groups I _ a P d shape rule R _ u τ w ker ok mark nn cap
  cases d with
  | graphic v D =>
    exact (gx card S H groups P D shape (rule.weaken (by omega)) u τ w ker ok mark nn cap).trans
      (Nat.cast_le.mpr (by omega))
  | cographic v D =>
    exact (cy card S H groups P D shape (rule.weaken (by omega)) u τ w ker ok mark nn cap).trans
      (Nat.cast_le.mpr (by omega))
  | matrix r D =>
    exact (mz card S H groups P D shape (rule.weaken (by omega)) u τ w ker ok mark nn cap).trans
      (Nat.cast_le.mpr (by omega))

end GroupOptimization.GeneralDeltaIP.AstraPacking.Word
