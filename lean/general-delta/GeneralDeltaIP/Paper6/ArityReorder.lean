import GeneralDeltaIP.Paper6.ArityGlobal
import GeneralDeltaChallenges.Paper6ArityAssembly
import GeneralDeltaIP.Paper6.SignedOutput

/-! # Reindexing the physical labels, annihilators, and normalized spectra -/

noncomputable section

set_option autoImplicit false

namespace GroupOptimization.GeneralDeltaIP.Paper.S6.Arity.Local.Splice

open Finset Matrix Module Function Polyhedra Binary PortMinor PortSign
open Gain.Reading Stable.Clause
open scoped Classical

variable {I Y : Type} {s t w r : ℕ} {h m n v : I → ℕ}
  {A : Panel Y t h m n} {R : ∀ i, Network (m i) (n i) (v i)}
  {e : Fin t ⊕ Fresh R ≃ Fin s}

open Replication

theorem physical_equiv (ok : ∀ i, (R i).Replaces (A.block i)) :
    ∃ f : Col (Y := Y) R ≃ Physical n Y, ⇑f = physical R := by
  let localEquiv (i : I) : (Σ j, Fin ((R i).size j)) ≃ Fin (n i) :=
    Equiv.ofBijective _ (ok i).partition
  let gather := Equiv.sigmaAssoc (fun i (j : Fin (n i)) ↦ Fin ((R i).size j))
  let f := Equiv.sumCongr (gather.trans (Equiv.sigmaCongrRight localEquiv)) (Equiv.refl Y)
  exact ⟨f,rfl⟩

variable {E F J : Type} (M : Matrix J E ℚ) (f : E ≃ F)

theorem relabel : Display.space (M.submatrix id f.symm) = copies (Display.space M) f.symm := by
  rw [Display.space,Display.space,copies,Submodule.map_span,← Set.range_comp]
  rfl

theorem relabel_mem (u : F → ℚ) :
    u ∈ Display.space (M.submatrix id f.symm) ↔ u ∘ f ∈ Display.space M := by
  rw [relabel]
  constructor
  · rintro ⟨w,hw,rfl⟩
    change (w ∘ ⇑f.symm) ∘ f ∈ Display.space M
    simpa [Function.comp_def] using hw
  intro h
  refine ⟨u ∘ f,h,?_⟩
  change (u ∘ f) ∘ f.symm = u
  ext i
  simp

theorem relabel_full (h : LinearIndependent ℚ M.row) :
    LinearIndependent ℚ (M.submatrix id f.symm).row :=
  h.map' (read ℚ f.symm) (LinearMap.ker_eq_bot.mpr (read_injective f.symm.surjective))

theorem annihilator [Fintype E] [Fintype J] (x : E → ℚ) :
    M *ᵥ x = 0 ↔ ∀ z ∈ Display.space M, z ⬝ᵥ x = 0 := by
  constructor
  · intro hz z h
    have mem : z ∈ Display.space M ↔ ∃ u, u ᵥ* M = z := by
      simp only [Display.space,Submodule.mem_span_range_iff_exists_fun,vecMul_eq_sum]
      rfl
    obtain ⟨u,rfl⟩ := mem.mp h
    rw [← dotProduct_mulVec,hz,dotProduct_zero]
  intro hz
  ext i
  exact hz _ (Submodule.subset_span (Set.mem_range_self i))

end GroupOptimization.GeneralDeltaIP.Paper.S6.Arity.Local.Splice
