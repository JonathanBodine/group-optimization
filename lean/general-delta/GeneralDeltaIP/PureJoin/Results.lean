import GeneralDeltaIP.PureJoin.Extend
import GeneralDeltaIP.RaiseSheet.Padding

/-! # Joining a regular core and a pure wiring on complementary columns

Separability puts both coordinate portions of a kernel vector back
in the kernel. The pure representation of the second portion has no
core term, so extending the potential readings by zero recovers it.
-/

namespace GroupOptimization.GeneralDeltaIP.Flow

open Matrix Finset Gain RaiseSheet

namespace PureJoin

variable {V : Type} {N h : ℕ} {T : Matrix (Fin h) (Fin N) ℤ} {B : Finset (Fin N)}

private theorem realize {F : Finset (Fin N)} {D : Wiring V F.card}
    (rep : D.Represents (restrictCols F T) ∅)
    {x : Fin N → ℝ} (supp : On F x) (ker : realMatrix T *ᵥ x = 0) :
    ∃ p, D.Odd p ∧ x = (extend F D).read p := by
  obtain ⟨z, p, empty, _, odd, eq⟩ := (rep.2.2 _).mp ((restrict_real T supp).trans ker)
  have zero : z = 0 := funext fun i ↦ empty i (notMem_empty _)
  rw [zero, zero_add] at eq
  refine ⟨p, odd, ?_⟩
  rw [← restore supp, eq, ← reading F D p, restore (supported F D p)]

private theorem read_kernel {F : Finset (Fin N)} {D : Wiring V F.card}
    (rep : D.Represents (restrictCols F T) ∅) {p : V → ℝ} (odd : D.Odd p) :
    realMatrix T *ᵥ (extend F D).read p = 0 := by
  rw [← restrict_real T (supported F D p), reading]
  exact (rep.2.2 _).mpr ⟨0, p, fun _ _ ↦ rfl, mulVec_zero _, odd, (zero_add _).symm⟩

theorem represents {D : Wiring V (univ \ B).card} (sep : Separable T B)
    (reg : Fits TUFamily (restrictCols B T)) (rep : D.Represents (restrictCols (univ \ B) T) ∅) :
    (extend (univ \ B) D).Represents T B := by
  refine ⟨core _ _ (fun _ hi h ↦ (mem_sdiff.mp h).2 hi), reg, fun x ↦ ?_⟩
  constructor
  · intro ker
    let u (i) := if i ∈ B then x i else 0
    have tu : realMatrix T *ᵥ u = 0 := sep x ker
    have supp : On (univ \ B) (x - u) := by
      intro i hi
      have mem : i ∈ B := by simpa using hi
      simp [u, mem]
    obtain ⟨p, odd, eq⟩ := realize rep supp (by rw [mulVec_sub, ker, tu, sub_zero])
    exact ⟨u, p, fun i hi ↦ by simp [u, hi], tu, odd, by rw [← eq, add_sub_cancel]⟩
  rintro ⟨u, p, _, tu, odd, rfl⟩
  rw [mulVec_add, tu, read_kernel rep odd, add_zero]

end PureJoin

theorem pureJoin : PureJoin := by
  intro q A N h T B sep reg fit
  obtain ⟨V, finite, D, rep, gr, pack⟩ := pure_of_fit fit
  refine Wired.fit ⟨V, finite, _, B, PureJoin.represents sep reg rep, PureJoin.grounded _ _ gr, ?_⟩
  rwa [PureJoin.graph]

end GroupOptimization.GeneralDeltaIP.Flow
