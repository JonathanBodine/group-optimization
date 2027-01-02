import GroupOptimization.DeltaModularIP.Shared.Cap.DisjointCap
import GroupOptimization.DeltaModularIP.Shared.Fractional.Program
import GroupOptimization.DeltaModularIP.Shared.IntegerProgramming.Rational

/-! # Compile rational minimization using one call to a rational maximizer -/

namespace GroupOptimization.DeltaModularIP.Shared

open IP GroupConstrainedIP GroupConstrainedIP.Certificates
open GroupSFM GroupSFM.Machine TrimodularIP.Program

/-- Both preprocessing steps and the subroutine are charged to the
original input size. No oracle or additional parameter is supplied. -/
theorem RationalAt.fractional {Δ : ℕ} (solve : RationalAt Δ) : FractionalAt Δ := by
  let Ω := {I : Fractional.Instance // RankMinors I.A Δ}
  let I : Ω → Fractional.Instance := Subtype.val
  let N := fun i ↦ (I i).m + (I i).n
  let src := fun i ↦ (I i).input
  have words : Time N (fun i ↦ (src i).words) := Fractional.inputWords.pull I
  let E := make N src words
  have arg : Act E src := Act.arg _ rfl
  have request := Fractional.reduceAct (I := I) arg
  have dim : Time E.N N := Small.base
  obtain ⟨q,d,e,run⟩ := solve
  obtain ⟨out,hout,ok⟩ := subroutine request dim fun i ↦ run (I i).reduce i.property
  have valid (i) : ∃ a, out i = Value.ipAnswer a ∧ (I i).Correct a := by
    obtain ⟨a,he,ha⟩ := ok i
    exact ⟨a,he,((I i).correct_iff a).mp ha⟩
  obtain ⟨p,d',e',hp⟩ := Act.finish (N := N) (src := src) (h := words)
    (accept := fun i y ↦ ∃ a, y = Value.ipAnswer a ∧ (I i).Correct a) hout valid
  exact ⟨p,d',e',fun J hJ ↦ hp ⟨J,hJ⟩⟩

theorem FractionalAt.mono {Δ D : ℕ} (solve : FractionalAt D) (h : Δ ≤ D) :
    FractionalAt Δ := by
  obtain ⟨q,d,e,run⟩ := solve
  exact ⟨q,d,e,fun I hp ↦ run I (fun r hr rows cols ↦ (hp r hr rows cols).trans h)⟩

end GroupOptimization.DeltaModularIP.Shared

/-! # The fractional extension at every determinant bound

Lineality removal handles arbitrary rank. The bound-three program is
available unconditionally from the trimodular solver.
-/

namespace GroupOptimization.DeltaModularIP.Shared

theorem SolvableAt.fractional {Δ : ℕ} (solve : SolvableAt Δ) (hΔ : 1 ≤ Δ) :
    FractionalAt Δ :=
  (solve.rational hΔ).fractional

/-- At Δ = 0 the program for bound one suffices by promise inclusion. -/
theorem fractionalExtension :
    open Polyhedra Matrix IP GroupSFM.Machine GroupConstrainedIP in
    ∀ Δ : ℕ, SolvableAt (max 1 Δ) → FractionalAt Δ :=
  fun _ solve ↦ (solve.fractional (le_max_left ..)).mono (le_max_right ..)

theorem SolvableForAllBounds.fractional (solve : SolvableForAllBounds) (Δ : ℕ) : FractionalAt Δ :=
  fractionalExtension Δ (solve _ (le_max_left ..))

end GroupOptimization.DeltaModularIP.Shared

/-! # Identical distance thresholds for spaces and instance kernels

The equivalence concerns the structural hypothesis only. No program for
searching for a comparison is needed in either direction.
-/

namespace GroupOptimization.DeltaModularIP.Shared

theorem kernelEquivalence :
    ∀ D a : ℕ,
      (∀ {ι : Type} [Fintype ι] (L : Submodule ℚ (ι → ℚ)), Cap.AtMost L D → d₂ L ≤ a) ↔
        (∀ I : Instance, I.Promised D → d₂ I.kernel ≤ a) := by
  intro D a
  constructor
  · exact fun h I hI ↦ h I.kernel (hI.kernel I)
  · intro h ι _ L hL
    obtain ⟨I,hI,_,_,hd⟩ := hL.exists_kernel_invariants
    exact hd.symm.trans_le (h I hI)

theorem boundedDistanceAt_iff_kernels (D : ℕ) :
    BoundedDistanceAt D ↔ ∃ a : ℕ, ∀ I : Instance, I.Promised D → d₂ I.kernel ≤ a :=
  exists_congr (kernelEquivalence D)

end GroupOptimization.DeltaModularIP.Shared
