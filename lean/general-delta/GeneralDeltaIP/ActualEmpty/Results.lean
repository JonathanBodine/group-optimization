import GeneralDeltaChallenges.ActualProgram
import GeneralDeltaIP.ActualRepair.Results
import GeneralDeltaIP.Cap.Bounds

/-! # The empty row presentation gives an empty list of signed columns -/

namespace GroupOptimization.GeneralDeltaIP.Actual

open Matrix Binary Cap Gain.Reading GroupSFM GroupSFM.Machine

private theorem empty_solution {N b q : ℕ} (R : Set (Fin N → ℚ))
    (Y : Matrix (Fin N) (Fin 0) ℤ) : Solution ⊥ R Y b q := by
  have simple : ∀ e, Simple (Y e) := fun e ↦ Or.inl (funext fun j ↦ Fin.elim0 j)
  have root : grounded Y := by
    intro S ne
    exact (ne (Finset.ext fun j ↦ Fin.elim0 j)).elim
  have empty : readings ℚ Y = ⊥ := by
    rw [readings,Set.range_eq_empty,Submodule.span_empty]
  have bound : rho (readings ℚ Y) ≤ 2 ^ q := by
    rw [empty,rho_bot]
    exact Nat.one_le_pow _ _ (by decide)
  refine ⟨simple,root,?_,?_,bound,packing simple root bound⟩
  · intro r _
    rw [empty]
    apply mem_dual.mpr
    intro x hx
    rw [show x = 0 from hx,zero_dotProduct]
  rw [empty,distance_self]
  exact Nat.zero_le _

theorem emptyLift {N m r b D k d : ℕ} (H : Matrix (Fin r) (Fin N) ℤ) (a z : Fin N → Fin m)
    (B : Fin b → IP.Fractions N) (zero : r = 0) :
    correct D k d H a z B (.pair (.integerMatrix H) (.integerMatrix H)) := by
  subst r
  let Y : Matrix (Fin N) (Fin 0) ℤ := 0
  let s : Fin 0 → Fin m := Fin.elim0
  refine ⟨0,s,Y,?_,fun i ↦ Fin.elim0 i,fun _ i ↦ Fin.elim0 i,?_⟩
  · have left : Value.integerMatrix H = Path.labels s :=
      congrArg (Value.vec 0) (funext fun i ↦ Fin.elim0 i)
    have right : H = Yᵀ := Matrix.ext fun i ↦ Fin.elim0 i
    exact congrArg₂ Value.pair left (congrArg Value.integerMatrix right)
  rw [Cap.rowSpace,Set.range_eq_empty,Submodule.span_empty]
  exact empty_solution _ _

end GroupOptimization.GeneralDeltaIP.Actual
