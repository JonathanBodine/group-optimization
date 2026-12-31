import GeneralDeltaIP.MarkLayout.Basic
import GeneralDeltaIP.WingChop.Results

/-! # Clearing and restoring private words on disjoint target blocks -/

namespace GroupOptimization.GeneralDeltaIP.Mark.Actual

open Binary Block Wing Function
open scoped Classical

variable {ι : Type} {n : ℕ} {B : Submodule (ZMod 2) (ι → ZMod 2)}
    {D : Fin n → Set ι} {e f : Fin n → Fin 3 → ι} {g : Fin n → Ports ι}
    {I H : Set ι} {x : ι → ZMod 2}

theorem exterior (layout : Layout D f) (i : Fin n) (j : Fin 3) :
    f i j ∉ ⋃ t, D t := by
  intro mem
  obtain ⟨t,ht⟩ := Set.mem_iUnion.mp mem
  by_cases same : t = i
  · subst t
    exact Set.disjoint_left.mp (layout.apart i) ht (Set.mem_range_self j)
  exact Set.disjoint_left.mp (layout.separate t i same) (.inl ht) (.inr (Set.mem_range_self j))

theorem off_H (apart : ∀ i, Disjoint H (D i)) {a : ι} (ha : a ∈ H) :
    a ∉ ⋃ i, D i := by
  intro mem
  obtain ⟨i,hi⟩ := Set.mem_iUnion.mp mem
  exact Set.disjoint_left.mp (apart i) ha hi

theorem merge (layout : Layout D f) {z : Fin n → ι → ZMod 2}
    (mem : ∀ i, z i ∈ B) (sub : ∀ i, support (z i) ⊆ D i) :
    ∃ y ∈ B, (∀ a, a ∉ ⋃ i, D i → y a = 0) ∧ ∀ i, ∀ a ∈ D i, y a = z i a := by
  refine ⟨∑ i, z i,B.sum_mem fun i _ ↦ mem i,?_,?_⟩
  · intro a ha
    rw [Finset.sum_apply]
    exact Finset.sum_eq_zero fun i _ ↦ by_contra fun live ↦
      ha (Set.mem_iUnion.mpr ⟨i,sub i live⟩)
  intro i a ha
  rw [Finset.sum_apply]
  exact Fintype.sum_eq_single i fun t ne ↦ by_contra fun live ↦
    Set.disjoint_left.mp (layout.separate t i ne) (.inl (sub t live)) (.inl ha)

theorem panel_iff (ad : ∀ i, Adapts B (D i) I (e i) (g i)) :
    collect g f x ∈ panel (center B I) H e f ↔
      ∃ y ∈ center B I, (∀ a ∈ H, y a = 0) ∧
        (∀ i j, g i j x = g i j y) ∧ ∀ i j, x (f i j) = y (f i j) := by
  constructor
  · rintro ⟨y,⟨hy,pin⟩,eq⟩
    refine ⟨y,hy,fun a ha ↦ congrFun (LinearMap.mem_ker.mp pin) ⟨a,ha⟩,?_,?_⟩
    · intro i j
      rw [(ad i).2.2 y hy j]
      exact (congrFun eq (i,.inl j)).symm
    exact fun i j ↦ (congrFun eq (i,.inr j)).symm
  rintro ⟨y,hy,pin,inside,outside⟩
  refine ⟨y,⟨hy,LinearMap.mem_ker.mpr (funext fun a ↦ pin _ a.property)⟩,?_⟩
  funext ⟨i,j⟩
  cases j with
  | inl k => exact ((inside i k).trans ((ad i).2.2 y hy k)).symm
  | inr k => exact (outside i k).symm

theorem chop_iff {A Z : Set ι} :
    x ∈ chop B Aᶜ Z ↔ (∀ a, a ∉ A → x a = 0) ∧
      ∃ w ∈ B, (∀ a ∈ Z, w a = 0) ∧ ∀ a ∈ A, x a = w a := by
  rw [mem_chop,compl_compl]
  constructor
  · rintro ⟨w,hw,pin,rfl⟩
    exact ⟨fun _ ha ↦ Set.indicator_of_notMem ha _,w,hw,pin,fun _ ha ↦ Set.indicator_of_mem ha _⟩
  rintro ⟨off,w,hw,pin,onA⟩
  refine ⟨w,hw,pin,?_⟩
  funext a
  by_cases ha : a ∈ A
  · rw [Set.indicator_of_mem ha,onA a ha]
  rw [Set.indicator_of_notMem ha,off a ha]

theorem correction {S : Set ι} {u : Ports ι} {y : ι → ZMod 2}
    (b : Boundary B S u) (loc : Local S u) (hy : y ∈ B)
    (proj : restrictCoords (ZMod 2) S x ∈ project B S) (same : ∀ j, u j x = u j y) :
    ∃ z ∈ B, support z ⊆ S ∧ ∀ a ∈ S, z a = x a - y a := by
  obtain ⟨v,hv,eq⟩ := mem_project.mp proj
  have read (a) (ha : a ∈ S) : v a = x a := congrFun eq ⟨a,ha⟩
  have sec := (b.kernel _ (B.sub_mem hv hy)).mp fun j ↦ by
    rw [map_sub,loc v x read j,same,sub_self]
  obtain ⟨z,hz,pin,val⟩ := mem_sectionSpace.mp sec
  refine ⟨z,hz,fun a ne ↦ by_contra fun out ↦ ne (congrFun pin ⟨a,out⟩),?_⟩
  intro a ha
  rw [← read a ha]
  exact congrFun val ⟨a,ha⟩

end GroupOptimization.GeneralDeltaIP.Mark.Actual
