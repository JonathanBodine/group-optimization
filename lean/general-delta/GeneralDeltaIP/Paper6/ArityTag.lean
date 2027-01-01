import GeneralDeltaIP.Paper6.ArityMarks
import GeneralDeltaIP.Replication.Read

/-! # Regular tagged private blocks in the original coordinates -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Paper.S6.Arity

open Finset Matrix Module Binary Function Block
open S2.PivotSearch
open scoped Classical

variable {E : Type} [Fintype E] {U : Rows E} {K D I R : Set E} {q : E → E}

theorem assign_marks (reg : Regular U) (P : Wing.Chart U Dᶜ) {t : Marks E}
    (mark : Covers P.space Dᶜ t) :
    PortChart.tagged (sectionSpace U D) (project U D) := by
  let V := directSum P.space (⊥ : Rows Unit)
  let f : D ⊕ Fin 3 → E ⊕ Unit := Sum.elim (fun i ↦ .inl i.val) t
  let W := Replication.copies V f
  have lift (x : E → F) (hx : x ∈ P.space) :
      Sum.elim (restrictCoords F D x) (reading x t) ∈ W := by
    refine ⟨Sum.elim x 0,mem_directSum.mpr ⟨hx,Submodule.zero_mem _⟩,?_⟩
    funext i
    cases i <;> rfl
  have read {w : D ⊕ Fin 3 → F} (hw : w ∈ W) :
      ∃ x ∈ P.space, w ∘ Sum.inl = restrictCoords F D x ∧
        w ∘ Sum.inr = reading x t := by
    obtain ⟨v,hv,rfl⟩ := hw
    obtain ⟨x,y⟩ := mem_directSum.mp hv
    have zero : v ∘ Sum.inr = 0 := (Submodule.mem_bot _).mp y
    refine ⟨_,x,rfl,?_⟩
    funext j
    change v (t j) = (Sum.elim (v ∘ Sum.inl) 0) (t j)
    cases t j with
    | inl => rfl
    | inr u => exact congrFun zero u
  have rp : Regular P.space := by
    have aux := Wing.Cost.center_regular (reg.sectionSpace P.slotsᶜ)
    rwa [compl_compl] at aux
  refine ⟨W,Replication.regular _ (rp.directSum regular_bot),?_,?_,?_⟩
  · intro w hw
    obtain ⟨x,hx,_,eq⟩ := read hw
    rw [eq]
    exact mark.even _ hx
  · intro z
    constructor
    · rintro ⟨x,hx,rfl⟩
      obtain ⟨a,ha,sub,eq⟩ := (P.basis x).exists
      have clear : x-a ∈ P.space := Wing.mem_center_iff.mpr
        ⟨U.sub_mem hx ha,fun i hi ↦ sub_eq_zero.mpr (eq _ ⟨P.inside hi,hi⟩).symm⟩
      have same : restrictCoords F D (x-a) = restrictCoords F D x := by
        funext i
        have zero : a i = 0 := by_contra fun ne ↦ sub ne i.property
        simp [zero]
      rw [← same]
      exact ⟨_,lift _ clear⟩
    rintro ⟨u,hu⟩
    obtain ⟨x,hx,eq,_⟩ := read hu
    exact mem_project.mpr ⟨x,hx.1,eq.symm⟩
  intro z
  constructor
  · intro hz
    obtain ⟨x,hx,zero,rfl⟩ := mem_sectionSpace.mp hz
    have off : ∀ i ∈ Dᶜ, x i = 0 := fun i hi ↦ congrFun zero ⟨i,hi⟩
    have mem : x ∈ P.space := Wing.mem_center_iff.mpr ⟨hx,fun _ hi ↦ off _ (P.inside hi)⟩
    rw [← (mark.exact _ mem).mpr off]
    exact lift _ mem
  intro hz
  obtain ⟨x,hx,eq,zero⟩ := read hz
  exact mem_sectionSpace.mpr ⟨x,hx.1,
    funext fun i ↦ (mark.exact _ hx).mp zero.symm i i.property,eq.symm⟩

theorem tagged_small (reg : Regular U) (one : cutOrder U D ≤ 1) :
    PortChart.tagged (sectionSpace U D) (project U D) := by
  obtain ⟨P⟩ := Wing.chart_exists U Dᶜ
  have bound : cutOrder U Dᶜ ≤ 1 := by rwa [cutOrder_compl]
  obtain ⟨t,mark⟩ := exists_marks P (by omega) (fun eq ↦ by omega)
  exact assign_marks reg P mark

theorem Lower.tagged (l : Lower U K q) (a : Anchors U K) (reg : Regular U)
    (w : Whole q D) (dis : Disjoint K D) (le : cutOrder U D ≤ 2) :
    PortChart.tagged (sectionSpace U D) (project U D) := by
  have bound : cutOrder U Dᶜ ≤ 2 := by rwa [cutOrder_compl]
  obtain ⟨P,sum⟩ := l.exterior a w.compl (Set.disjoint_left.mp dis) bound
  obtain ⟨t,mark⟩ := exists_marks P bound sum
  exact assign_marks reg P mark

end GroupOptimization.GeneralDeltaIP.Paper.S6.Arity
