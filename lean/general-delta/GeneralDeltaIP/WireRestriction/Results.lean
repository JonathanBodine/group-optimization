import GeneralDeltaIP.WireRestriction.Core
import GeneralDeltaIP.RaiseSheet.Padding

/-! # Kernel representation after contraction

On the original core every potential difference vanishes. Thus if
a kernel vector is supported on the retained coordinates, so are
both summands of its decomposition. The potential then descends to
the quotient. Conversely, a quotient potential pulls back to an odd
potential with zero differences at all omitted coordinates.
-/

namespace GroupOptimization.GeneralDeltaIP.Gain

open Finset Matrix Wiring RaiseSheet

namespace Wiring

variable {V U : Type} {N h : ℕ} {T : Matrix (Fin h) (Fin N) ℤ}
    {D : Wiring V N} {F B : Finset (Fin N)} {E : Wiring U F.card} {π : V → U}

theorem QuotientMap.read_comp (Q : D.QuotientMap F E π) (p : U → ℝ) :
    D.read (p ∘ π) ∘ F.orderEmbOfFin rfl = E.read p := by
  funext i
  simp [read, Q.src, Q.dst]

theorem QuotientMap.read_kernel (Q : D.QuotientMap F E π) (rep : D.Represents T B)
    {p : U → ℝ} (odd : E.Odd p) : realMatrix (restrictCols F T) *ᵥ E.read p = 0 := by
  have support : On F (D.read (p ∘ π)) := by
    intro i hi
    simp [read, Q.pin i hi]
  have pull : D.Odd (p ∘ π) := by
    intro v
    simpa only [Function.comp_apply, Q.rev] using odd (π v)
  rw [← Q.read_comp, restrict_real T support]
  exact (rep.2.2 _).mpr ⟨0, p ∘ π, fun _ _ ↦ rfl, mulVec_zero _, pull, (zero_add _).symm⟩

private theorem supported (core : D.Core B) {u : Fin N → ℝ} {p : V → ℝ}
    (hu : On B u) (hx : On F (u + D.read p)) : On F u ∧ On F (D.read p) := by
  have keepU : On F u := by
    intro i hi
    by_cases mem : i ∈ B
    · obtain ⟨src, dst⟩ := core i mem
      simpa [read, src, dst] using hx i hi
    exact hu i mem
  exact ⟨keepU, fun i hi ↦ by simpa [keepU i hi] using hx i hi⟩

end Wiring

theorem wireRestriction : WireRestriction := by
  intro V U N h D F E π Q T B rep
  refine ⟨Q.core rep.1, keep_regular rep.2.1 F, fun x ↦ ?_⟩
  constructor
  · intro ker
    have tx : realMatrix T *ᵥ pad F x = 0 := by
      rw [← restrict_real T (off x),
        show pad F x ∘ F.orderEmbOfFin rfl = x from funext (at_col x)]
      exact ker
    obtain ⟨u, p, hu, tu, odd, eq⟩ := (rep.2.2 _).mp tx
    have hx := off x
    rw [eq] at hx
    obtain ⟨uf, pf⟩ := Wiring.supported rep.1 hu hx
    obtain ⟨z, hz, rfl⟩ := Q.factor p odd pf
    refine ⟨u ∘ F.orderEmbOfFin rfl, z, ?_, (restrict_real T uf).trans tu, hz, ?_⟩
    · exact fun i hi ↦ hu _ (fun e ↦ hi (mem_keep.mpr e))
    rw [← Q.read_comp]
    funext i
    exact (at_col x i).symm.trans (congrFun eq _)
  rintro ⟨u, p, _, ker, odd, rfl⟩
  rw [mulVec_add, ker, Q.read_kernel rep odd, add_zero]

end GroupOptimization.GeneralDeltaIP.Gain
