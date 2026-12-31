import GeneralDeltaIP.HeightBound.Basic

/-! # Bounded height on an unsigned union of words -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Terrain

open Finset Matrix Module Function
open Gain
open GroupOptimization.GeneralDeltaIP.Flow
open scoped Classical

private theorem full {n k : ℕ} {P : Gain.Family} {T : Matrix (Fin k) (Fin n) ℤ}
    (fit : Fits P T) : Fits P (restrictCols univ T) := by
  suffices aux : ∀ m (h : (univ : Finset (Fin n)).card = m),
      Fits P (T.submatrix id (univ.orderEmbOfFin h)) from aux _ rfl
  intro m h
  have eq : n = m := by simpa using h
  cases eq
  have ident : (OrderIso.refl (Fin n)).toOrderEmbedding = univ.orderEmbOfFin h :=
    orderEmbOfFin_unique' h (fun _ ↦ mem_univ _)
  rw [← ident]
  exact fit

theorem heights : Heights := by
  intro q c
  refine ⟨3*c+3,0,?_⟩
  intro n k T fit one lim
  obtain ⟨D,ok,pres,pack,_⟩ := view_of_fit fit
  refine ⟨∅,by simp,?_⟩
  rw [sdiff_empty]
  apply full
  refine ⟨_,T,D,rfl,ok,pres,pack,?_⟩
  intro h eq
  cases eq
  exact heightBound T D ok pres one lim

end GroupOptimization.GeneralDeltaIP.Terrain
