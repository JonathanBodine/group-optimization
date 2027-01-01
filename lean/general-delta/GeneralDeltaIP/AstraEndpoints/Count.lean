import GeneralDeltaIP.AstraEndpoints.Columns
import GeneralDeltaIP.AstraSystems.Selection

/-! # Lemma 11.1. Counting used points and recovering the unique coordinates. -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Astra.Endpoints

open Matrix Polyhedra IP GroupConstrainedIP GroupSFM GroupSFM.Machine
open scoped Classical

open Finset Module Function Binary Circuits PortSign PortMinor

variable {p n m r k : ℕ} {T : Matrix (Fin p) (Fin n) ℤ} {I : Fin p → Fin n}
  {P : Matrix (Fin m) (Fin n) ℚ} {a : Fin k → Fin m → ℚ}

theorem count (tu : T.IsTotallyUnimodular) (piv : T.submatrix id I = 1)
    (zero : ∀ i, P.col (I i) = 0) (ha : AffineIndependent ℚ a) (hp : Permitted T P a)
    (con : spans T I) (pos : 0 < P.rank) : (used T P a).ncard = P.rank+1 := by
  obtain ⟨s,u,inj,eq⟩ := Systems.enumerate (used T P a)
  cases s with
  | zero =>
    have e : P = 0 := by
      ext i j
      have h : P.col j = 0 := by
        by_contra nz
        obtain ⟨l,hl,_⟩ := columns tu piv zero hp j nz
        rw [← eq] at hl
        obtain ⟨v,_⟩ := hl
        exact Fin.elim0 v
      exact congrFun h i
    simp [e] at pos
  | succ s =>
    have low : s ≤ P.rank := by
      refine rank_lower (T := T) (v := a ∘ u) (ha.comp_embedding ⟨u,inj⟩) ?_
      intro i j d
      exact pairs tu piv ha hp con (u i) (by rw [← eq];exact ⟨_,rfl⟩)
        (u j) (by rw [← eq];exact ⟨_,rfl⟩) (inj.ne d)
    obtain ⟨A,f⟩ := factor tu piv zero hp u eq
    have up : P.rank ≤ s := by
      rw [f]
      exact (rank_mul_le_left ..).trans ((rank_le_card_width _).trans_eq (Fintype.card_fin _))
    rw [← eq,Set.ncard_range_of_injective inj,Nat.card_fin,le_antisymm up low]

theorem terminalDifferences : TerminalDifferences := by
  intro p n m k r T I P a tu piv zero ha hp con rk pos
  refine ⟨(count tu piv zero ha hp con (by omega)).trans (by rw [rk]),
    pairs tu piv ha hp con,?_⟩
  intro u inj hu
  obtain ⟨A,e⟩ := factor tu piv zero hp u hu
  have ind : Injective (chain (a ∘ u)).mulVec := independent (ha.comp_embedding ⟨u,inj⟩)
  refine ⟨A,e,?_,?_,?_⟩
  · have le := rank_mul_le_right (chain (a ∘ u)) (overQ A)
    rw [← e,rk] at le
    rw [linearIndependent_iff_card_eq_finrank_span, Set.finrank,
      ← rank_eq_finrank_span_row,Fintype.card_fin]
    exact le_antisymm le ((rank_le_card_height _).trans_eq (Fintype.card_fin _))
  · intro i
    have f : chain (a ∘ u) *ᵥ (overQ A).col (I i) = P.col (I i) :=
      congrArg (fun M ↦ Matrix.col M (I i)) e.symm
    have h := ind (f.trans ((zero i).trans (mulVec_zero _).symm))
    ext j
    exact Int.cast_eq_zero (α := ℚ) |>.mp (congrFun h j)
  intro H he
  have h (i) : chain (a ∘ u) *ᵥ H.col i = chain (a ∘ u) *ᵥ (overQ A).col i :=
    congrArg (fun M ↦ Matrix.col M i) (he.symm.trans e)
  ext i j
  exact congrFun (ind (h j)) i

end GroupOptimization.GeneralDeltaIP.Astra.Endpoints
