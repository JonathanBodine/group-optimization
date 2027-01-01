import GeneralDeltaIP.Paper6.ArityExact

/-! # Realizing the exact marker signals of the computed cells -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Paper.S6.Arity

open Finset Matrix Module Binary Function Block
open Clique Relations Terminal
open scoped Classical

open Terminal.LocalLift

variable {E J R M : Type} [Fintype E] [Fintype J] [Fintype R] {A : Space E}
  {g : Bits E →ₗ[F] Bits R} {q p : E → J} {f : Bits E →ₗ[F] Bits M}

theorem Levels.realize (h : Levels A g q p)
    (w : Bits (Marker (splitSpace A p) p)) :
    ∃ x, Matches g w x ∧ Reduced (splitSpace A p) p g x := by
  let X := splitSpace A p
  have local_word (j : J) : ∃ y ∈ piece X p j,
      g y = g (load X p (part (tag X p) w j)) ∧
      (y ≠ 0 → Pair.Elementary (piece X p j) y ∧ g y ≠ 0) := by
    let z := load X p (part (tag X p) w j)
    have hz : z ∈ piece X p j := load_part w j
    by_cases zero : g z = 0
    · exact ⟨0,Submodule.zero_mem _,(map_zero g).trans zero.symm,fun ne ↦ (ne rfl).elim⟩
    have mem : z ∈ keep A (fiber p j) := (split_piece A p j) ▸ hz
    obtain ⟨y,elem,same⟩ := h.elementary j _ ⟨z,mem,rfl⟩ zero
    have el : Pair.Elementary (piece X p j) y := (split_piece A p j).symm ▸ elem
    exact ⟨y,el.1,same,fun _ ↦ ⟨el,same.trans_ne zero⟩⟩
  choose y mem same small using local_word
  refine ⟨fun i ↦ y (p i) i,?_,?_⟩
  · intro j
    rw [assemble mem]
    exact same j
  intro j
  rw [assemble mem]
  exact small j

theorem Levels.mapping [Fintype M] (h : Levels A g q p)
    (ker : LinearMap.ker g = A ⊓ LinearMap.ker f) (mapping : Pair.Mapping A f) :
    Pair.Mapping (A.comap (load (splitSpace A p) p)) (f.comp (load (splitSpace A p) p)) := by
  refine ⟨fun w hw ↦ mapping.1 _ hw,?_⟩
  intro w hw
  obtain ⟨x,match_x,red⟩ := h.realize w
  have eq : f x = f (load (splitSpace A p) p w) :=
    (LocalLift.transfer ker (show load (splitSpace A p) p w ∈ A from hw.1) match_x.total).2
  rw [LinearMap.comp_apply,← eq]
  by_cases nz : x = 0
  · simp [nz]
  exact mapping.2 _ (LocalLift.elementary h.stage ker hw match_x red nz)

end GroupOptimization.GeneralDeltaIP.Paper.S6.Arity
