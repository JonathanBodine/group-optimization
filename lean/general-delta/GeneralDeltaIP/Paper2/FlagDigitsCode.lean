import GeneralDeltaIP.Paper2.FlagInputCode
import GeneralDeltaIP.Paper2.FlagTestBound

/-! # Sparse count vectors, bounded floors and integrality tests -/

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

theorem digits_code (d : ℕ) (hr : SP E (fun u ↦ .idx (r u))) {i : ∀ u, Fin ((r u+1)^d)}
    (key : SP E (fun u ↦ .idx (i u).val)) :
    SP E (fun u ↦ .integerVector (digits (r u) d (i u))) := by
  induction d with
  | zero =>
    refine hr.vector fun D _ _ ↦ (Run.zeroQ D).congr fun u ↦ ?_
    simp [digits]
  | succ d ih =>
    have s := hr.add (.one E)
    have len := PathSlots.power d s
    have j := s.unpackVertex (j := i) len key
    have v := ih (i := fun u ↦ Graphic.Grid.row (i u)) (len.gridRow s key)
    refine hr.vector fun F l t ↦ ?_
    have a := ((j.pull l).eq t).iteQ (Run.oneQ F) (Run.zeroQ F)
    exact (a.addQ ((v.pull l).entry t)).congr fun u ↦ by
      simp [digits,bump,Graphic.Grid.col]

theorem floor_code {x : Ω → ℚ} (len : SP E (fun u ↦ .idx (n u)))
    (a : SP E (fun u ↦ .rat (x u))) (h : ∀ u, |x u| ≤ (n u : ℚ)) :
    SP E (fun u ↦ .rat (⌊x u⌋ : ℚ)) := by
  have aux (u) : 0 ≤ x u + (n u : ℚ) ∧ x u + (n u : ℚ) ≤ ((n u+n u : ℕ) : ℚ) := by
    obtain ⟨l,r⟩ := abs_le.mp (h u)
    rw [Nat.cast_add]
    constructor <;> linarith
  have c := TrimodularIP.Margin.Code.floorCode (len.add len) (a.addQ len.castQ) aux
  exact (c.subQ len.castQ).congr fun u ↦ by simp [Int.floor_add_natCast]

theorem whole_code {x : ∀ u, Fin (n u) → ℚ}
    (len : SP E (fun u ↦ .idx (r u))) (v : SP E (fun u ↦ .rats (x u)))
    (h : ∀ u j, |x u j| ≤ (r u : ℚ)) : SP E (fun u ↦ .bit (decide (Whole (x u)))) := by
  refine (v.len.all (R := fun u j ↦ ∃ z : ℤ, (z:ℚ) = x u j) ?_).iff fun u ↦ whole_iff.symm
  intro _ l i
  have a := (v.pull l).entry i
  refine ((floor_code (len.pull l) a (fun u ↦ h u.1 u.2)).eqQ a).iff fun u ↦ ?_
  constructor
  · exact fun h ↦ ⟨_,h⟩
  · rintro ⟨z,hz⟩
    rw [← hz,Int.floor_intCast]

end GroupOptimization.GeneralDeltaIP.Paper.S2.ShortFlag
