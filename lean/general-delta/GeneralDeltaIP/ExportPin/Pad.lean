import GeneralDeltaChallenges.ExportRegular
import GeneralDeltaIP.RaiseSheet.Padding

/-! # A private circuit on surviving coordinates is an original circuit -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Flow

open Finset Matrix Module Cap
open scoped Classical

open Circuits Gain Gain.RaiseSheet

variable {N h r : ℕ} {M : Matrix (Fin h) (Fin N) ℤ} {P : Matrix (Fin r) (Fin N) ℤ}
  {F : Finset (Fin N)}

theorem read_pad {R : Type} [AddCommMonoid R] (x : Fin F.card → R) :
    pad F x ∘ F.orderEmbOfFin rfl = x := funext (at_col x)

theorem pad_reading (P : Matrix (Fin r) (Fin N) ℤ) (x : Fin F.card → ℤ) :
    P *ᵥ pad F x = restrictCols F P *ᵥ x := by
  rw [← restrict_int P (off x),read_pad]

theorem pad_circuit {x : Fin F.card → ℤ} (hc : Circuit (null (restrictCols F M)) x) :
    Circuit (null M) (pad F x) := by
  have mem : M *ᵥ pad F x = 0 := by
    rw [pad_reading]
    exact mem_null.mp hc.elementary.mem
  refine ⟨⟨?_,mem_null.mpr mem,?_⟩,?_⟩
  · intro e
    have zero := realVec_eq_zero.mp e
    apply hc.elementary.ne
    exact realVec_eq_zero.mpr (by rw [← read_pad x,zero]; rfl)
  · intro y hy ny sub
    rw [support_realVec] at sub ⊢
    let f := F.orderEmbOfFin rfl
    have hF : On F y := by
      intro i hi
      by_contra ne
      exact sub (show i ∈ Function.support y from ne) (off x i hi)
    have nonzero : y ∘ f ≠ 0 := by
      intro z
      apply ny
      rw [← restore hF]
      exact (congrArg (pad F) z).trans (map_zero _)
    have ker : y ∘ f ∈ null (restrictCols F M) := (restrict_real M hF).trans hy
    have incl : Function.support (y ∘ f) ⊆ Function.support (realVec x) := by
      rw [support_realVec]
      intro j hj
      exact fun eq ↦ sub (show f j ∈ Function.support y from hj) ((at_col x j).trans eq)
    have eq := hc.elementary.minimal _ ker nonzero incl
    rw [support_realVec] at eq
    refine Set.Subset.antisymm sub ?_
    intro i hi
    have inF : i ∈ F := by by_contra miss; exact hi (off x _ miss)
    obtain ⟨j,rfl⟩ : i ∈ Set.range (F.orderEmbOfFin rfl) := by rw [range_orderEmbOfFin]; exact inF
    exact show j ∈ Function.support (y ∘ f) by
      rw [eq]
      exact fun h ↦ hi ((at_col x j).trans h)
  apply Nat.eq_one_of_dvd_one
  rw [← hc.primitive]
  apply Finset.dvd_gcd
  intro j _
  have d := Finset.gcd_dvd (s := univ) (f := fun i ↦ (pad F x i).natAbs)
    (mem_univ (F.orderEmbOfFin rfl j))
  rwa [at_col x] at d

theorem SmallExports.restrict (h : SmallExports M P) (F : Finset (Fin N)) :
    SmallExports (restrictCols F M) (restrictCols F P) := by
  intro z hz
  rw [← pad_reading]
  exact h _ (pad_circuit hz)

end GroupOptimization.GeneralDeltaIP.Flow
