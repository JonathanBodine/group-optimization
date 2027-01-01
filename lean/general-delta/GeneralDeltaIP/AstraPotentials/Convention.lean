import GeneralDeltaChallenges.AstraPotentials
import GeneralDeltaIP.Paper6.PotentialSolve
import GeneralDeltaIP.Paper6.TableScalar

/-! # Recovering box intermediates and translating signs in Theorem 16.1 -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Astra.Potentials

open Matrix Polyhedra IP GroupConstrainedIP GroupSFM GroupSFM.Machine
open scoped Classical

open Finset Paper.S6 Paper.S6.Potential FlowPrivate ResiduePatterns Stable Stable.Box

theorem scalar {T : Rows} (a : RootCosts T) : T.Scalar := by
  intro h
  obtain ⟨l,u,C,c,t⟩ := a h
  refine ⟨l,u,C,c,?_⟩
  intro x p q hp hq g e f
  have y := Tables.box_mid e f (Tables.plane_add e.1 hp.2.1) (z := x+p) (by
    intro i
    simp only [Pi.add_apply]
    have := abs_le.mp (Tables.compatible hp hq g i)
    omega)
  have z := Tables.box_mid e f (Tables.plane_add e.1 hq.2.1) (z := x+q) (by
    intro i
    simp only [Pi.add_apply]
    have := abs_le.mp (Tables.compatible hp hq g i)
    omega)
  exact ⟨y,z,t _ _ _ hp hq g e y z f⟩

theorem cycle (J : Component) (i : Fin J.s) (x : Fin J.n → ℤ) :
    cycd (terminal J i x) = J.key i x := by
  funext a
  fin_cases a <;> simp [cycd,terminal,Component.key,Fin.reduceFinMk,sub_eq_add_neg,add_comm]

theorem accepted (P : Cluster) (x : P.Point) : feasible P x ↔ P.feasible x := by
  simp only [feasible,cycle,Cluster.feasible,Component.feasible]

theorem cost_eq (P : Cluster) (x : P.Point) : cost P x = -P.gain x := by
  simp only [cost,Cluster.gain,Component.gain,neg_dotProduct,← Finset.sum_neg_distrib]
  exact sum_congr rfl fun _ _ ↦ by ring

theorem covers {P : Cluster} {X : List P.Point} {g d : ℕ} (h : P.Hits g d X) :
    Covers P g d X := by
  refine ⟨fun x hx ↦ (accepted P x).mpr (h.1 x hx),?_⟩
  intro H _ _ f a b x e
  obtain ⟨y,v,w,t⟩ := h.2 f a b x ((accepted P x).mp e)
  exact ⟨y,v,w,by rw [cost_eq,cost_eq]; exact neg_le_neg t⟩

theorem tablesOnPotentials : TablesOnPotentials := by
  intro q g d
  obtain ⟨a,u,e,t⟩ := simultaneous q g d
  refine ⟨a,u,e,fun P h ↦ ?_⟩
  obtain ⟨w,y,run,c,b,l,X,f,r⟩ := t P fun i ↦
    ⟨fun j ↦ scalar ((h i).costs j),(h i).consistent,(h i).packed⟩
  exact ⟨w,y,run,c,b,l,X,f,covers r⟩

end GroupOptimization.GeneralDeltaIP.Astra.Potentials
