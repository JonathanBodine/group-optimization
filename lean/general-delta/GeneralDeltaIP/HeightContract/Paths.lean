import GeneralDeltaIP.HeightContract.Classes

/-! # Connectivity of the nonfixed classes

Every vertex in such a class is free. A generating identification
therefore gives an equality or an edge, also on the reversed sheet.
-/

namespace GroupOptimization.GeneralDeltaIP.Terrain.Collapse

open Finset Gain
open scoped Classical

variable {n : ℕ} {D : Atlas n} {F : Finset (Fin n)}

private noncomputable def fiber {V U : Type} [Fintype V] (π : V → U) (u : U) :=
  univ.filter fun v ↦ π v = u

private theorem mem {V U : Type} [Fintype V] {π : V → U} {u : U} {v : V}
    (h : π v = u) : v ∈ fiber π u := mem_filter.mpr ⟨mem_univ _,h⟩

private theorem walk {u : Label D F} (ok : D.Local) (ne : turn D F u ≠ u)
    {x y} (path : Joined D F x y) (hx : label D F x = u) :
    ∃ k, D.G.Walk (fiber (label D F) u) k x y := by
  have nonfixed {v} (h : label D F v = u) : D.G.rev v ≠ v :=
    free D F (by rw [h]; exact ne)
  induction path with
  | refl => exact ⟨0,.here (mem hx)⟩
  | edge j pin =>
    have hy := ((same D F).mpr (.edge j pin)).symm.trans hx
    rcases ok.link j (nonfixed hx) (nonfixed hy) with eq | edge
    · rw [← eq]
      exact ⟨0,.here (mem hx)⟩
    exact ⟨1,.step (mem hx) edge (.here (mem hy))⟩
  | opposite j pin =>
    have hy := ((same D F).mpr (.opposite j pin)).symm.trans hx
    have orig {v} (h : label D F (D.G.rev v) = u) : D.G.rev v ≠ v :=
      fun eq ↦ nonfixed h (congrArg D.G.rev eq)
    rcases ok.link j (orig hx) (orig hy) with eq | edge
    · rw [← eq]
      exact ⟨0,.here (mem hx)⟩
    exact ⟨1,.step (mem hx) (D.G.flip edge) (.here (mem hy))⟩
  | symm p ih =>
    obtain ⟨_,rev⟩ := ih (((same D F).mpr p).trans hx)
    exact ⟨_,rev.symm⟩
  | trans p _ ih ij =>
    obtain ⟨_,first⟩ := ih hx
    obtain ⟨_,last⟩ := ij (((same D F).mpr p).symm.trans hx)
    exact ⟨_,first.trans last⟩

theorem contraction (ok : D.Local) (F : Finset (Fin n)) :
    D.G.Contraction (atlas D F).G (label D F) := by
  refine ⟨onto D F,fun _ ↦ rfl,fun _ _ e ↦ e.2.2,?_⟩
  intro x y eq ne
  exact walk (u := label D F x) ok ne ((same D F).mp eq) rfl

end GroupOptimization.GeneralDeltaIP.Terrain.Collapse
