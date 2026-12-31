import GeneralDeltaIP.WireOrientation.Core
import GeneralDeltaIP.WireOrientation.Links
import GeneralDeltaIP.PotentialStep.Basis

/-! # Renaming the measurements by a permutation

The inverse permutation restores the original coordinates of a
kernel vector. The regular core is pulled back by the permutation
and the literal graph is unchanged.
-/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Gain

open Matrix Finset

namespace Wiring.Orientation

variable {V : Type} {N h : ℕ} {T : Matrix (Fin h) (Fin N) ℤ}
  {B : Finset (Fin N)} {D : Wiring V N}

def rename (D : Wiring V N) (e : Fin N ≃ Fin N) : Wiring V N :=
  { D with src := D.src ∘ e, dst := D.dst ∘ e }

theorem rename_links (D : Wiring V N) (e : Fin N ≃ Fin N) (x y : V) :
    (∃ i, D.Link i x y) ↔ ∃ i, (rename D e).Link i x y := by
  constructor
  · rintro ⟨i, edge⟩
    obtain ⟨j, rfl⟩ := e.surjective i
    exact ⟨j, edge⟩
  rintro ⟨j, edge⟩
  exact ⟨e j, edge⟩

private theorem perm_mul (T : Matrix (Fin h) (Fin N) ℤ) (e : Fin N ≃ Fin N) (x : Fin N → ℝ) :
    realMatrix (T.submatrix id e) *ᵥ x = realMatrix T *ᵥ (x ∘ e.symm) := by
  ext i
  simpa [mulVec, dotProduct, realMatrix] using
    e.sum_comp (fun j ↦ (T i j : ℝ) * x (e.symm j))

theorem rename_represents (rep : D.Represents T B) (e : Fin N ≃ Fin N) :
    (rename D e).Represents (T.submatrix id e) (univ.filter fun i ↦ e i ∈ B) := by
  refine ⟨fun i hi ↦ rep.1 _ (mem_filter.mp hi).2, core_copy_regular rep.2.1 e e.surjective, ?_⟩
  intro x
  rw [perm_mul, rep.2.2]
  constructor
  · rintro ⟨u, p, supp, ker, odd, eq⟩
    refine ⟨u ∘ e, p, fun i hi ↦ supp _ (fun hb ↦ hi (mem_filter.mpr ⟨mem_univ _, hb⟩)),
      ?_, odd, ?_⟩
    · simpa [perm_mul, Function.comp_def] using ker
    funext i
    simpa [rename, read] using congrFun eq (e i)
  rintro ⟨u, p, supp, ker, odd, eq⟩
  rw [perm_mul] at ker
  refine ⟨u ∘ e.symm, p, fun i hi ↦ supp _ (by simp [hi]), ker, odd, ?_⟩
  funext i
  simpa [rename, read] using congrFun eq (e.symm i)

end Wiring.Orientation

theorem potentialRename : PotentialRename := by
  intro q A N h T fit e
  obtain ⟨V, finite, D, B, rep, ground, pack⟩ := wired_of_fit fit
  obtain ⟨graph, gr⟩ := Wiring.same_links (D := D) (E := Wiring.Orientation.rename D e)
    (A := A) rfl (Wiring.Orientation.rename_links D e)
  exact Wired.fit ⟨V, finite, _, _, Wiring.Orientation.rename_represents rep e,
    gr ground, graph ▸ pack⟩

end GroupOptimization.GeneralDeltaIP.Gain
