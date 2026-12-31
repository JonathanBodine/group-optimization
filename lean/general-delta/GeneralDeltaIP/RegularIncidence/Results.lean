import GeneralDeltaChallenges.RecoverTerminal
import GeneralDeltaIP.PathSpace.Binary
import GeneralDeltaIP.Binary.Duality
import GeneralDeltaIP.Cost.Basic
import GeneralDeltaIP.BinaryAdvance.Basic

/-! # Binary incidence matrices and the cost of dualizing a comparison -/

namespace GroupOptimization.GeneralDeltaIP.RecoverRegular

open GroupSFM GroupSFM.Machine PathTest BinaryCode Binary Polyhedra
open scoped Classical

theorem incidence_ok : Incidence := by
  intro n p a c
  let G : Digraph p n := ⟨a,c⟩
  have eq : G.incidence.map (Int.castRingHom (ZMod 2)) = incidence a c := by
    ext i j
    simp [G,Digraph.incidence,incidence]
  have span : Binary.rowSpace G.incidence = space (incidence a c) := by
    rw [Binary.rowSpace,eq]
    rfl
  exact ⟨span.symm.trans (incidence_tension G),p,G.incidence,incidence_tu G,span⟩

theorem incidenceCode : IncidenceCode := by
  intro Ω E n p a c src
  refine src.fst.vec fun _ l v ↦ (src.snd.fst.len.pull l).vec fun _ q j ↦ ?_
  have tail := ((src.snd.fst.pull (q.trans l)).get (i := fun i ↦ i.2) j).eqFin (v.pull q)
  have head := ((src.snd.snd.pull (q.trans l)).get (i := fun i ↦ i.2) j).eqFin (v.pull q)
  refine ((head.conj tail.neg).disj (tail.conj head.neg)).iff fun i ↦ ?_
  change (c i.1.1 i.2 = i.1.2 ∧ ¬ a i.1.1 i.2 = i.1.2 ∨
    a i.1.1 i.2 = i.1.2 ∧ ¬ c i.1.1 i.2 = i.1.2) ↔
    incidence (a i.1.1) (c i.1.1) i.1.2 i.2 ≠ 0
  by_cases x : c i.1.1 i.2 = i.1.2 <;> by_cases y : a i.1.1 i.2 = i.1.2 <;>
    simp [incidence,x,y]

theorem dualCost : DualCost := by
  intro ι _ U W
  have := finrank_add_finrank_dual U
  have := finrank_add_finrank_dual W
  have := finrank_dual_inf_dual U W
  have := codimSum_add_twice_finrank_inf U W
  have := codimSum_add_twice_finrank_inf (dual U) (dual W)
  omega

end GroupOptimization.GeneralDeltaIP.RecoverRegular
