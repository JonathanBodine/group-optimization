import GeneralDeltaChallenges.FocusGraph
import GeneralDeltaIP.FocusView.Results
import GeneralDeltaIP.DeviceWords.Basic

/-! # Local equations for a graphic center

Singleton potentials outside a block's contacts vanish on every edge
seen by that block, so their lifts pair trivially with local equations.
-/

namespace GroupOptimization.GeneralDeltaIP.Focus

open Binary Block Function Relations
open scoped Classical

theorem graphModel_of_parts (evals : Evaluation) (contacts : GraphContacts) : GraphModel := by
  intro E M C V _ _ _ _ U G p q f view shape four
  obtain ⟨g,eq,eval⟩ := evals U G p q f view
  refine ⟨V,inferInstance,dual (U ⊓ LinearMap.ker f),g,eq,?_,?_,?_⟩
  · intro T x hx
    refine mem_dual.mpr fun y hy ↦ ?_
    rw [Device.Words.dot]
    apply mem_dual.mp hx
    exact (wholeView U _ p q f view y hy.1 T).mp
      (fun _ _ ↦ congrFun (LinearMap.mem_ker.mp hy.2) _)
  · intro x hx
    have zero : f 0 = G.diff (fun _ ↦ 1) := by
      rw [map_zero]
      funext i
      exact (sub_self (1 : ZMod 2)).symm
    simpa [dotProduct] using (eval x hx 0 U.zero_mem _ zero).symm
  intro c
  obtain ⟨T,size,ends⟩ := contacts G (q c) four (shape c)
  refine ⟨T,size,?_⟩
  intro x hx localx v hv
  by_contra outside
  let z : Bits V := Pi.single v 1
  have mem : G.diff z ∈ U.map f := by
    rw [view.image]
    exact ⟨z,rfl⟩
  obtain ⟨y,hy,read⟩ := mem
  have off : Set.EqOn (f y) 0 (q c) := by
    rw [read]
    intro j hj
    obtain ⟨head,tail⟩ := ends j hj
    have h : G.head j ≠ v := fun e ↦ outside (e ▸ head)
    have t : G.tail j ≠ v := fun e ↦ outside (e ▸ tail)
    change z (G.head j) - z (G.tail j) = 0
    simp [z,h,t]
  have keep : (fiber p c).indicator x = x := by
    funext i
    by_cases hi : i ∈ fiber p c
    · exact Set.indicator_of_mem hi _
    rw [Set.indicator_of_notMem hi]
    exact (of_not_not fun nz ↦ hi (localx nz) : x i = 0).symm
  have zero := mem_dual.mp hx _ ((view.remove y hy c).mp off)
  rw [← Device.Words.dot,keep,dotProduct_comm,eval x hx y hy z read] at zero
  exact hv (by simpa [z,dotProduct_single] using zero)

end GroupOptimization.GeneralDeltaIP.Focus
