import GeneralDeltaIP.AstraPacking.TraceKernel
import GeneralDeltaIP.AstraPacking.Orientation
import GeneralDeltaIP.AstraPacking.AxisStack

/-! # Lemma 17.1. The trace-coordinate lattice on any collection of bags -/
noncomputable section
namespace GroupOptimization.GeneralDeltaIP.AstraPacking.Joins
open Matrix Finset StarRefinement LaminarTrees Paper.S2.Assembly
open scoped Classical

variable {E I J : Type} [Fintype E] [Fintype I] [Fintype J]
  {n : ℕ} {o : Output} {s : Finset (Index o)}

theorem subtrees : Subtrees := by
  intro o n proper spec s
  have h : Valid o n := ⟨proper,spec⟩
  obtain ⟨T,ord⟩ := enumerate h s
  obtain ⟨α,a⟩ := ord.signs h
  have sep := ord.separate h
  let A := turned o s α
  have ann : ∀ j, A *ᵥ Triple.chi T j = 0 := a.ann ord h
  refine ⟨T,α,_,ord,a,Triple.signing sep A (a.tu h) ann,?_⟩
  intro y
  rw [fromRows_mulVec,Triple.changed_mul sep]
  constructor
  · intro e i
    have k : Triple.chi T *ᵥ y = 0 := funext fun j ↦ congrFun e (.inr j)
    refine ⟨Triple.lift T y,Triple.copies sep k,?_⟩
    funext r
    rw [← local_row]
    exact congrFun e (.inl ⟨i,r⟩)
  intro e
  funext z
  rcases z with ⟨i,r⟩|j
  · obtain ⟨x,p,k⟩ := e i
    change turned o s α ⟨i,r⟩ ⬝ᵥ Triple.lift T y = 0
    rw [Triple.replace sep p _ (fun j ↦ congrFun (ann j) ⟨i,r⟩),local_row,k]
    rfl
  obtain ⟨i,_⟩ := (info j).2.2
  obtain ⟨_,p,_⟩ := e i
  exact congrFun (Triple.zero p) j

end GroupOptimization.GeneralDeltaIP.AstraPacking.Joins