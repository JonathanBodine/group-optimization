import GeneralDeltaChallenges.GridBiclique
import GeneralDeltaIP.GridDirect.Results

/-! # Slicing independent circuits and removing whole components -/

namespace GroupOptimization.GeneralDeltaIP.Grid

open Binary Relations Mark Block
open scoped Classical

variable {E : Type} [Fintype E] {U : Space E} {P : Set (Set E)}

theorem Direct.dep_union (dir : Direct U P) : Dep U (⋃₀ P) := by
  induction P, P.toFinite using Set.Finite.induction_on with
  | empty =>
    rw [Set.sUnion_empty]
    exact Dep.empty _
  | @insert C P fresh _ ih =>
    have c : C ∈ insert C P := Set.mem_insert _ _
    have sep : Disjoint C (⋃₀ P) := by
      apply Set.disjoint_left.mpr
      rintro i hi ⟨D,d,id⟩
      exact Set.disjoint_left.mp (dir.apart C c D (Set.mem_insert_of_mem _ d)
        (fun eq ↦ fresh (eq.symm ▸ d))) hi id
    rw [Set.sUnion_insert]
    exact (dir.circuit C c).dependency.add (ih (dir.subset (Set.subset_insert _ _))) sep

theorem sliceCircuits : SliceCircuits := by
  intro E _ U P Q W dir sub choose
  let K := ⋃₀ (W '' Q)
  let J := (⋃₀ P) \ K
  have inj : Set.InjOn W Q := by
    intro C c D d eq
    obtain ⟨i,hi⟩ := (choose C c).2
    by_contra ne
    exact Set.disjoint_left.mp (dir.apart C (sub c) D (sub d) ne)
      ((choose C c).1 hi) ((choose D d).1 (eq.subset hi))
  have inside : K ⊆ ⋃₀ P := by
    rintro i ⟨_,⟨C,c,rfl⟩,hi⟩
    exact ⟨C,sub c,(choose C c).1 hi⟩
  have cut (C : Set E) (c : C ∈ Q) : C ∩ K = W C := by
    refine Set.Subset.antisymm ?_ (fun i hi ↦ ⟨(choose C c).1 hi,W C,⟨C,c,rfl⟩,hi⟩)
    rintro i ⟨ic,_,⟨D,d,rfl⟩,id⟩
    have eq : C = D := by
      by_contra ne
      exact Set.disjoint_left.mp (dir.apart C (sub c) D (sub d) ne) ic ((choose D d).1 id)
    rwa [eq]
  have remain (C : Set E) (c : C ∈ Q) : C \ J = W C := by
    rw [← cut C c]
    ext i
    have : i ∈ C → i ∈ ⋃₀ P := fun h ↦ ⟨C,sub c,h⟩
    simp only [J,Set.mem_sdiff,Set.mem_inter_iff]
    tauto
  refine ⟨inj,inside,cut,Reserve.direct ?_ ?_⟩
  · apply (pinBundle U P J dir.bundle Set.sdiff_subset).1.subset
    rintro _ ⟨C,c,rfl⟩
    obtain ⟨i,hi⟩ := (choose C c).2
    have m := (remain C c).symm.subset hi
    exact ⟨C,⟨sub c,fun le ↦ m.2 (le m.1)⟩,remain C c⟩
  rintro _ ⟨C,c,rfl⟩
  rw [← remain C c]
  exact (dir.circuit C (sub c)).dependency.pin J

theorem removeWhole : RemoveWhole := by
  intro E _ U P S C D e dir sub out c d dep whole
  let Q := {H ∈ P | H ≠ C ∧ H ≠ D ∧ H ⊆ S}
  have inc : Q ⊆ P := fun _ h ↦ h.1
  have eq : ⋃₀ Q = S \ (C ∪ D) := by
    apply Set.Subset.antisymm
    · rintro i ⟨H,⟨h,hc,hd,hs⟩,hi⟩
      exact ⟨hs hi,fun m ↦ m.elim (Set.disjoint_left.mp (dir.apart H h C c hc) hi)
        (Set.disjoint_left.mp (dir.apart H h D d hd) hi)⟩
    rintro i ⟨si,off⟩
    obtain ⟨H,h,hi⟩ := sub si
    have hc : H ≠ C := fun eq ↦ off (.inl (eq ▸ hi))
    have hd : H ≠ D := fun eq ↦ off (.inr (eq ▸ hi))
    have hs := (whole H h hc hd).resolve_left fun empty ↦ empty.subset ⟨si,hi⟩
    exact ⟨H,⟨h,hc,hd,hs⟩,hi⟩
  have components := (dir.subset inc).dep_union
  rw [eq] at components
  have result := dep.sdiff components (Set.sdiff_subset.trans (Set.subset_insert _ _))
  have rest : insert e S \ (S \ (C ∪ D)) = insert e (S ∩ (C ∪ D)) := by
    have miss : e ∉ S := fun h ↦ out (sub h)
    ext i
    by_cases same : i = e
    · simp [same,miss]
    by_cases si : i ∈ S <;> by_cases ic : i ∈ C <;> simp [same,si,ic]
  rwa [rest] at result

end GroupOptimization.GeneralDeltaIP.Grid
