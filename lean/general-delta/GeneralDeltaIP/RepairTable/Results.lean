import GeneralDeltaChallenges.RepairTable
import GeneralDeltaIP.RepairRows.Results
import GeneralDeltaIP.Binary.Metric

/-! # Restricting corrected tables after physical pins -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.PairRepair

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Block

variable {I J E M : Type} {U V W L : Space I} {A B D K O S : Set I}
    {x y z : Bits I} {m n k r s t : ℕ} {T R Q : Relations.Rel E M}

theorem faithful_iff : Faithful T ↔ sees T (physical E M) := by
  constructor
  · intro h x hx hz
    refine h hx T.zero_mem ?_
    ext e
    exact hz _ ⟨e,rfl⟩
  intro h x hx y hy eq
  refine h.agree hx hy ?_
  rintro _ ⟨e,rfl⟩
  exact congrFun eq e

theorem tableSection : TableSection := by
  intro E M _ _ T D faithful W
  let P := (Sum.inl : E → E ⊕ M) '' D
  have detect := faithful_iff.mp faithful
  obtain ⟨A,sub,base,_⟩ := chartOn W _ (detect.restrict (cut_le T P))
  have both : sees T (A ∪ P) := by
    intro x hx vanish
    exact base.1 x (mem_cut.mpr ⟨hx,fun i hi ↦ vanish i (.inr hi)⟩)
      (fun i hi ↦ vanish i (.inl hi))
  have free : onto T A := by
    intro y
    obtain ⟨x,hx,eq⟩ := base.2 y
    exact ⟨x,cut_le _ _ hx,eq⟩
  obtain ⟨C,part,apart,full⟩ := thinList T A P free both
  refine ⟨A,A ∪ C,Set.subset_union_left,Set.union_subset sub
    (part.trans (Set.image_subset_range _ _)),base,full,?_⟩
  intro i hi x rel
  refine ⟨cut_le _ _ rel.1,?_⟩
  rintro j (hj | hj)
  · exact rel.2 j hj
  have ne : j ≠ i := fun eq ↦ Set.disjoint_left.mp apart (eq.symm ▸ hi) hj
  exact ((mem_cut.mp rel.1).2 j (part hj)).trans (ite_eq_right ne).symm

theorem sup_cost [Fintype I] (h : W ≤ U ⊔ V) :
    finrank (ZMod 2) W ≤ finrank (ZMod 2) ↥(U ⊓ W) + finrank (ZMod 2) V := by
  have le := Submodule.finrank_mono (sup_le le_sup_left h : U ⊔ W ≤ U ⊔ V)
  have a := Submodule.finrank_sup_add_finrank_inf_eq U W
  have b := Submodule.finrank_sup_add_finrank_inf_eq U V
  omega

theorem spanDistance : SpanDistance := by
  intro I J _ _ f g A F diff
  have left : rows f A ≤ rows g A ⊔ F := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,hi,rfl⟩
    exact Submodule.mem_sup.mpr ⟨_,Submodule.subset_span ⟨i,hi,rfl⟩,_,diff i hi,by abel⟩
  have right : rows g A ≤ rows f A ⊔ F := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,hi,rfl⟩
    exact Submodule.mem_sup.mpr ⟨_,Submodule.subset_span ⟨i,hi,rfl⟩,_,F.neg_mem (diff i hi),by abel⟩
  rw [distance_le_iff,inf_comm]
  exact ⟨sup_cost left,by rw [inf_comm]; exact sup_cost right⟩

theorem map_rows (f : J → Bits I) (B : Set J) (h : Bits I →ₗ[ZMod 2] Bits M) :
    (rows f B).map h = rows (h ∘ f) B := by
  rw [rows,Submodule.map_span,Set.image_image]
  rfl

theorem chartCompare : ChartCompare := by
  intro E M _ _ T B F base edit
  choose! f mem unit using (onUnits T B).mp base.2
  have idn : IdentityRows T B f := ⟨base,fun i hi ↦ ⟨mem i hi,unit i hi⟩⟩
  have eq := (rowsSection T B f idn B Set.Subset.rfl).1
  rw [Set.sdiff_self,cut_empty] at eq
  choose! e use small using fun i hi ↦ edit i hi _ (idn.2 i hi)
  let g (i) := marks E M (f i) - e i
  refine ⟨rows g B,?_,?_⟩
  · apply Submodule.span_le.mpr
    rintro _ ⟨i,hi,rfl⟩
    exact Submodule.subset_span ⟨Submodule.subset_span ⟨i,hi,rfl⟩,small i hi⟩
  rw [← eq,map_rows]
  apply spanDistance
  intro i hi
  simpa [g] using use i hi

theorem tablePinned : TablePinned := by
  intro E M _ _ T k faithful cost D
  obtain ⟨A,B,sub,phys,sm,lg,ext⟩ := tableSection T D faithful
  obtain ⟨F,r,err⟩ := cost B phys lg
  obtain ⟨V,gen,dist⟩ := chartCompare _ _ F sm (fun i hi x h ↦
    err i (sub hi) x (ext i hi x h))
  exact ⟨V,gen,dist.trans r⟩

end GroupOptimization.GeneralDeltaIP.PairRepair
