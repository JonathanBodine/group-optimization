import TrimodularIP.Obstruction.Homogeneous
import TrimodularIP.Linkage.Two
import TrimodularIP.Positive.Finite

/-! # The local finite obstruction, Lemma 6.11 -/

set_option autoImplicit false
noncomputable section

namespace GroupOptimization.TrimodularIP.Obstruction

open Circuits Representatives Sites Sites.Projection Linkage Matrix Finset Function
open scoped Classical

variable {ι κ τ : Type} [Fintype ι] {n : ℕ} {D : Matrix ι (Fin n) ℤ}
  {F : Matrix κ (Fin n) ℝ} {γ r e u : Fin n → ℤ} {I J S T U : Finset ι}
  {x y z d : Fin n → ℝ} {i j a b : ι} {k : κ} {P Q : Form n}
  {h : LocalData D F γ I}

variable [Fintype κ] {q : Index ι κ → ℤ} {p l : ι} {w : ι → ℝ}

/-- Explicit bound under H1 and H2 alone. -/
theorem Isolated.bound (H : Isolated h S) (hex : Excludes D F γ) :
    S.card ≤ ramseyBound 5 := by
  by_contra! hc
  obtain ⟨T,_,hT,H',hm,i,hi,j,hj,hne,x,y,d,hd⟩ := H.force_crossing hex hc
  exact H'.no_two_covers hT.ge (two_covers h hex H'.subset hi hj hne hd (.inl hm))

/-- The uniform local form used by the positive branch in §10. -/
theorem finite : Positive.FiniteObstruction := by
  refine ⟨ramseyBound 5,?_⟩
  intro ι κ _ _ n D F γ I h hex S hs hh hu hm
  exact Isolated.bound ⟨hs,hh,hu,hm⟩ hex

end GroupOptimization.TrimodularIP.Obstruction
