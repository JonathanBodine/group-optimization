import GeneralDeltaChallenges.MarkStar
import GeneralDeltaIP.CellGraph.Graphic
import GeneralDeltaIP.Replication.Read

/-! # The six-coordinate graphic gadget for a star

The left coordinates read the three pair sums of the right coordinates.
Each defining equation is a vertex of the reduced incidence matrix of K₄.
-/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Mark.Star

open Binary Replication

def equations : (Fin 3 ⊕ Fin 3 → ZMod 2) →ₗ[ZMod 2] (Fin 3 → ZMod 2) :=
  read (ZMod 2) Sum.inl - differences.comp (read (ZMod 2) Sum.inr)

def gadget := LinearMap.ker equations

theorem mem_gadget {x : Fin 3 ⊕ Fin 3 → ZMod 2} :
    x ∈ gadget ↔ x ∘ Sum.inl = differences (x ∘ Sum.inr) := by
  rw [gadget, LinearMap.mem_ker, equations, LinearMap.sub_apply, sub_eq_zero]
  rfl

/-- Each column has a missing incidence among the three rows. -/
theorem graphic : Regular gadget := by
  apply Pair.graphicKernel equations
  intro i
  have zero : ∃ k, equations (Pi.single i 1) k = 0 := by
    cases i with
    | inl j =>
      refine ⟨j + 1, ?_⟩
      fin_cases j <;> decide
    | inr j =>
      refine ⟨j.rev, ?_⟩
      fin_cases j <;> decide
  obtain ⟨k,hk⟩ := zero
  have small : ({k}ᶜ : Set (Fin 3)).ncard ≤ 2 := by
    rw [Set.ncard_compl]
    simp
  rw [Nat.card_coe_set_eq]
  refine (Set.ncard_le_ncard ?_).trans small
  intro j hj h
  apply hj
  rw [show j = k from h]
  convert hk using 3

theorem triangle : Triangle gadget Sum.inl := by
  refine ⟨Sum.inl_injective,fun a b c ↦ ?_⟩
  constructor
  · rintro ⟨x,hx,rfl,rfl,rfl⟩
    have eq (i) : x (.inl i) = differences (x ∘ Sum.inr) i :=
      congrFun (mem_gadget.mp hx) i
    rw [eq,eq,eq]
    exact (by decide : ∀ u v w : ZMod 2, v + w = (u + v) + (u + w))
      (x (.inr 0)) (x (.inr 1)) (x (.inr 2))
  rintro rfl
  let z : Fin 3 → ZMod 2 := ![0,a,b]
  refine ⟨Sum.elim (differences z) z,mem_gadget.mpr rfl,zero_add a,zero_add b,rfl⟩

end GroupOptimization.GeneralDeltaIP.Mark.Star
