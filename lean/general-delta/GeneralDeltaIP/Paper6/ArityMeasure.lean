import GeneralDeltaIP.Paper6.ArityRoute

/-! # Boundary values from functionals annihilating the private rows -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Paper.S6.Arity.Local

open Finset Matrix Module Binary Function Block
open Polyhedra Schur PortMinor PortSign Clique Relations
open scoped Classical

variable {h m n : ℕ} {B : Input h m n}

namespace Input
variable {u : Labels m n → Labels m n} {V : Type} [Fintype V]
  {t : Bits (Fin n) →ₗ[F] Bits (Site m ⊕ V)}

theorem Drawing.measure (d : Drawing (B := B) u V t) {D : Set (Labels m n)}
    [Fintype D] (cell : B.Cell u D) (g : Bits D →ₗ[F] F)
    (kill : ∀ q ∈ sectionSpace (rowSpace B.board) D, g q = 0) :
    ∃ a b, ∀ w x, Prices B u t w x → g (restrictCoords F D w) = x b - x a := by
  have mem : cost g ∈ project (dual (rowSpace B.board)) D := by
    rw [← dual_sectionSpace,mem_dual]
    exact fun q hq ↦ (calc_cost g q).trans (kill q hq)
  obtain ⟨z,hz,eq⟩ := mem_project.mp mem
  obtain ⟨ha,simple⟩ := d.selected cell hz
  have : Nonempty (Site m ⊕ V) := ⟨.inl (Fin.last m)⟩
  obtain ⟨a,b,get⟩ := endpoint simple
  refine ⟨a,b,fun w x agree ↦ ?_⟩
  have pin : restrictCoords F Dᶜ (D.indicator z) = 0 :=
    funext fun j ↦ Set.indicator_of_notMem j.property _
  have ok : restrictCoords F D (D.indicator z) = cost g :=
    Eq.trans (funext fun j ↦ Set.indicator_of_mem j.property _) eq
  rw [← get x,← agree _ ha,dotProduct_comm,dotProduct_restrictCoords D _ _ pin,
    ok,calc_cost]

end Input

end GroupOptimization.GeneralDeltaIP.Paper.S6.Arity.Local
