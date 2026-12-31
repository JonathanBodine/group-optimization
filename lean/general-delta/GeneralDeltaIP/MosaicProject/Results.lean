import GeneralDeltaChallenges.MosaicEdges
import GeneralDeltaIP.CellMinor.Results
import GeneralDeltaIP.CellGraph.Results
import GeneralDeltaIP.Pair.Cells

/-! # Projecting cells without losing the names of their blocks -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Mosaic

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Block Grid Prune

variable {E M I J C V : Type} {U W : Space E} {Z : Space M} {X : Space I}
    {S T P D : Set E} {p : E → C} {f : I → E} {x : Bits E} {n k m d b : ℕ}

open Pair.CellMinor

theorem mask (h : Focus.Model U p) (S : Set E) : Focus.Model (Pair.onSet U S) p := by
  obtain ⟨V,_,A,g,rfl,hg⟩ := h
  refine ⟨V,inferInstance,Pair.onSet A S,g,?_,?_,fun x hx ↦ hg.2.1 x (Pair.mem_onSet.mp hx).1,?_⟩
  · rw [Pair.onSet,Pair.onSet,inf_right_comm]
  · intro T x hx
    obtain ⟨ha,hs⟩ := Pair.mem_onSet.mp hx
    refine Pair.mem_onSet.mpr ⟨hg.1 T x ha,fun i hi ↦ hs ?_⟩
    by_cases mem : i ∈ p ⁻¹' T
    · exact fun hz ↦ hi ((Set.indicator_of_mem mem x).trans hz)
    exact (hi (Set.indicator_of_notMem mem x)).elim
  intro c
  obtain ⟨W,hw,sub⟩ := hg.2.2 c
  exact ⟨W,hw,fun x hx ↦ sub x (Pair.mem_onSet.mp hx).1⟩

theorem keep [Fintype E] [Fintype C] (h : Focus.Model U p) (S : Set E) :
    Focus.Model (project U S) (p ∘ Subtype.val) := by
  obtain ⟨V,_,A,g,rfl,hg⟩ := h
  obtain ⟨f,hf,kill,eq⟩ := Pair.CellMinor.clear hg S
  obtain ⟨r,hr⟩ := factor kill
  exact ⟨V,inferInstance,project A S,r,eq.symm.trans (factor_project hr),cells_factor hf hr⟩

theorem projectCells : ProjectCells :=
  fun _ _ h S ↦ ⟨keep h S, keep (mask h S) S⟩

theorem fullCells : FullCells := by
  rintro E C _ _ U p ⟨V,_,A,g,rfl,hg⟩ free
  have top : A = ⊤ := by
    apply top_unique
    intro x _
    rw [← Pair.CellGraph.splitCells p x]
    refine A.sum_mem fun c _ ↦ ?_
    have mem : restrictCoords (ZMod 2) (fiber p c) x ∈ project (A ⊓ LinearMap.ker g) (fiber p c) := by
      rw [free c]
      trivial
    obtain ⟨y,hy,eq⟩ := mem_project.mp mem
    have same : (fiber p c).indicator x = (fiber p c).indicator y := by
      funext i
      by_cases hi : i ∈ fiber p c
      · rw [Set.indicator_of_mem hi,Set.indicator_of_mem hi]
        exact (congrFun eq ⟨i,hi⟩).symm
      rw [Set.indicator_of_notMem hi,Set.indicator_of_notMem hi]
    change (fiber p c).indicator x ∈ A
    rw [same]
    exact hg.1 {c} y hy.1
  rw [top] at hg ⊢
  refine ⟨V,inferInstance,g,?_,top_inf_eq _⟩
  intro i
  apply Pair.support_le_two (hg.2.1 _ Submodule.mem_top)
  obtain ⟨W,size,sub⟩ := hg.2.2 (p i)
  have within : support (Pi.single i 1 : Bits E) ⊆ p ⁻¹' {p i} := by
    intro j hj
    obtain rfl : j = i := by_contra fun ne ↦ hj (Pi.single_eq_of_ne ne _)
    exact rfl
  exact (Nat.card_mono W.toFinite (sub _ Submodule.mem_top within)).trans size

end GroupOptimization.GeneralDeltaIP.Mosaic
