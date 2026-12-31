import GeneralDeltaIP.WireQuotient.Map
import GeneralDeltaIP.WireQuotient.Classes
import GeneralDeltaIP.Mirror.Basic

/-! # Nonfixed classes are connected in the pair graph

A pinned link may touch ground and therefore need not be a pair edge.
Inside a nonfixed fiber, however, both ends project to the same
nonfixed literal. The entire chain of identifications lifts to a walk
in the original pair graph, confined to that fiber.
-/

namespace GroupOptimization.GeneralDeltaIP.Gain

open Finset
open scoped Classical

namespace Wiring.Pins

variable {V : Type} [Fintype V] {N : ℕ} {D : Wiring V N} {F : Finset (Fin N)}

private noncomputable def fiber {U : Type} (π : V → U) (u : U) : Finset V :=
  univ.filter fun v ↦ π v = u

private theorem mem_fiber {U : Type} {π : V → U} {u : U} {v : V} (eq : π v = u) :
    v ∈ fiber π u := mem_filter.mpr ⟨mem_univ _, eq⟩

private theorem in_fiber {u : Label D F} (ne : (wire D F).rev u ≠ u)
    {x y : V} (path : Joined D F x y) (hx : label D F x = u) :
    ∃ k, D.graph.Walk (fiber (label D F) u) k x y := by
  have free {v} (hv : label D F v = u) : D.rev v ≠ v :=
    (quotient D F).nonfixed (by rw [hv]; exact ne)
  induction path with
  | refl => exact ⟨0, .here (mem_fiber hx)⟩
  | @edge x y i pin link =>
    have hy := ((eq_label D F).mpr (.edge pin link)).symm.trans hx
    have adj : D.graph.adj x y :=
      link.elim (fun h ↦ Or.inl ⟨free hx, free hy, i, h⟩)
        (fun h ↦ Or.inr ⟨free hy, free hx, i, h⟩)
    exact ⟨1, .step (mem_fiber hx) adj (.here (mem_fiber hy))⟩
  | symm p ih =>
    obtain ⟨k, walk⟩ := ih (((eq_label D F).mpr p).trans hx)
    exact ⟨k, walk.symm⟩
  | trans p _ ih ij =>
    obtain ⟨_, first⟩ := ih hx
    obtain ⟨_, last⟩ := ij (((eq_label D F).mpr p).symm.trans hx)
    exact ⟨_, first.trans last⟩

theorem contraction (D : Wiring V N) (F : Finset (Fin N)) :
    D.graph.Contraction (wire D F).graph (label D F) := by
  have q := quotient D F
  refine ⟨q.onto, q.rev, fun _ _ edge ↦ q.lift_adj edge, ?_⟩
  intro x y eq ne
  exact in_fiber (u := label D F x) ne ((eq_label D F).mp eq) rfl

end Wiring.Pins

open Wiring.Pins

theorem wireQuotient : WireQuotient := by
  intro V _ N D F
  exact ⟨Label D F, Fintype.ofSurjective _ (onto D F), wire D F, Wiring.Pins.label D F,
    quotient D F, contraction D F⟩

end GroupOptimization.GeneralDeltaIP.Gain
