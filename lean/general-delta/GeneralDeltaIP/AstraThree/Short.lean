import GeneralDeltaChallenges.AstraTraceBases
import GeneralDeltaChallenges.AstraPrepare
import GeneralDeltaIP.Paper6.ChartsBoth

/-! # Theorem 11.3(ii). Remove the redundant closing price for a rank-one block. -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Astra.Three

open Matrix Polyhedra IP GroupConstrainedIP GroupSFM GroupSFM.Machine
open scoped Classical

open Finset Module Function Binary PortMinor Terminals Systems
open Paper.S6.Arity.Local Paper.S6.Arity.Local.Splice

open Paper.S6.Charts

theorem short_product {n p : ℕ} {R : Type} [CommRing R] (T : Mat ℤ p n) (A : Mat ℤ 1 n)
    (z : Fin p ⊕ Fin 1 → R) :
    z ᵥ* (shortRows T A).map (Int.castRingHom R) =
      Sum.elim (z ∘ Sum.inl ᵥ* T.map (Int.castRingHom R) +
        z ∘ Sum.inr ᵥ* A.map (Int.castRingHom R)) (z ∘ Sum.inr) := by
  ext i
  cases i with
  | inl i => exact congrFun (row_product (T := T) (A := A) z) (.inl i)
  | inr i =>
    exact (congrFun (row_product (T := T) (A := A) z) (.inr i.castSucc)).trans (read_marks _ i)

theorem singleTrace : SingleTrace := by
  intro p n k T A e h
  refine ⟨(both T A e h).2.1.submatrix _ _,?_⟩
  intro R _ x θ
  constructor
  · rintro ⟨u,rfl⟩
    refine ⟨Sum.elim u θ,short_product _ _ _,fun y eq ↦ ?_⟩
    dsimp only at eq
    rw [short_product] at eq
    have z : y ∘ Sum.inr = θ := funext fun j ↦ congrFun eq (.inr j)
    have a : y ∘ Sum.inl ᵥ* T.map (Int.castRingHom R) = u ᵥ* T.map (Int.castRingHom R) := by
      apply add_right_cancel (b := θ ᵥ* A.map (Int.castRingHom R))
      funext j
      simpa only [Sum.elim_inl,z] using congrFun eq (.inl j)
    ext j
    cases j with
    | inl j =>
      have b := congrFun a (e (.inl j))
      rw [private_row h.pivot,private_row h.pivot] at b
      exact b
    | inr j => exact congrFun z j
  rintro ⟨u,eq,_⟩
  rw [short_product] at eq
  have k : u ∘ Sum.inr = θ := funext fun j ↦ congrFun eq (.inr j)
  exact ⟨u ∘ Sum.inl,by rw [← k]; exact funext fun j ↦ (congrFun eq (.inl j)).symm⟩

end GroupOptimization.GeneralDeltaIP.Astra.Three
