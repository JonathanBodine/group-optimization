import GeneralDeltaIP.GridDepend.Basic
import GeneralDeltaIP.GridSelect.Dual
import GeneralDeltaIP.GridCo.Basic
import GeneralDeltaIP.GridOrdered.Basic

/-! # Circuit supports and splitting dependencies across zero overlap -/

namespace GroupOptimization.GeneralDeltaIP.Grid

open Binary Relations Mark Block
open scoped Classical

variable {E : Type} [Fintype E] {U : Space E} {S T : Set E}

theorem Circuit.dependency (h : Circuit U S) : Dep U S :=
  h.cocut.word (Set.Subset.antisymm (Set.subset_univ _) (sub_hull _ _))

theorem Dep.exists_circuit (s : Dep U S) (ne : S.Nonempty) : ∃ C ⊆ S, Circuit U C := by
  obtain ⟨x,hx,rfl⟩ := s
  have flat : Flat (dual U) Set.univ :=
    Set.Subset.antisymm (Set.subset_univ _) (sub_hull _ _)
  obtain ⟨C,sub,co⟩ := (coSupport _ _ flat).2.2 x hx ne
  exact ⟨C,sub,(circuitDual U C).mpr co⟩

/-- Zero overlap ensures that all readings on the first side survive pinning
the second side. -/
theorem project_center_of_overlap (zero : overlap U S T = 0) :
    project (center U T) S = project U S := by
  refine Submodule.eq_of_le_of_finrank_eq (project_mono inf_le_left _) ?_
  change rk (center U T) S = rk U S
  have := Outside.pin_rank U T S
  have := (overlap_zero_iff U S T).mp zero
  omega

theorem Dep.of_pin (s : Dep (center U T) S) (zero : overlap U S T = 0) : Dep U S := by
  obtain ⟨x,hx,eq⟩ := s
  refine ⟨x,mem_dual.mpr ?_,eq⟩
  intro y hy
  have mem : restrictCoords (ZMod 2) S y ∈ project (center U T) S :=
    (project_center_of_overlap zero).ge (mem_project.mpr ⟨y,hy,rfl⟩)
  obtain ⟨z,hz,same⟩ := mem_project.mp mem
  refine Eq.trans ?_ (mem_dual.mp hx z hz)
  apply Finset.sum_congr rfl
  intro i _
  by_cases hit : i ∈ S
  · have sameAt : z i = y i := congrFun same ⟨i,hit⟩
    rw [sameAt]
  have off : x i = 0 := by
    by_contra nz
    exact hit (eq.subset ⟨Set.mem_univ _,nz⟩)
  rw [off,mul_zero,mul_zero]

theorem Dep.split (s : Dep U (S ∪ T)) (dis : Disjoint S T) (zero : overlap U S T = 0) :
    Dep U S ∧ Dep U T := by
  have left : Dep U S := by
    apply Dep.of_pin _ zero
    have eq : (S ∪ T) \ T = S := by
      ext i
      have : i ∈ S → i ∉ T := fun hi ↦ Set.disjoint_left.mp dis hi
      simp only [Set.mem_sdiff,Set.mem_union]
      tauto
    rw [← eq]
    exact s.pin T
  refine ⟨left,?_⟩
  have eq : (S ∪ T) \ S = T := by
    ext i
    have : i ∈ S → i ∉ T := fun hi ↦ Set.disjoint_left.mp dis hi
    simp only [Set.mem_sdiff,Set.mem_union]
    tauto
  rw [← eq]
  exact s.sdiff left Set.subset_union_left

theorem circuitSupport : CircuitSupport := by
  intro E _ U S
  exact ⟨Circuit.dependency,Dep.exists_circuit,fun _ dis zero s ↦ s.split dis zero⟩

end GroupOptimization.GeneralDeltaIP.Grid
