import GeneralDeltaIP.Paper3.SubwallBudget

/-!
# One of two independent subgraphs strictly decreases the budget
-/

noncomputable section

set_option autoImplicit false

namespace GroupOptimization.GeneralDeltaIP.Paper.S3

namespace Subwall

open Binary Relations Function Saturation Cap Replication
open Module (finrank)
open scoped Classical

variable {E V I J : Type} {U W : Space E} {L : Submodule ℚ (E → ℚ)}
    {S T : Set E} {a b : E → V} {m n r : ℕ}

def Independent (W : Space E) (S T : Set E) : Prop :=
  Disjoint S T ∧ ∀ z ∈ W, ∃ y ∈ W, Set.EqOn y 0 S ∧ Set.EqOn y z T

variable [Fintype E]

theorem copies_le [Fintype I] (L : Submodule ℚ (E → ℚ)) {f : I → E} (inj : Injective f) :
    rho (copies L f) ≤ rho L ∧ copies (modTwo L) f ≤ modTwo (copies L f) := by
  let e := Equiv.ofInjective f inj
  have factor {K : Type} [Field K] (H : Submodule K (E → K)) :
      copies H f = copies (project H (Set.range f)) e := by
    rw [copies,copies,project,← Submodule.map_comp]
    rfl
  rw [factor L,factor (modTwo L),rho_copies e.surjective,modTwo_copies e.surjective]
  exact ⟨rho_project_le _ _,Submodule.map_mono (project_modTwo_le _ _)⟩

theorem Independent.cap (free : Independent (modTwo L) S T)
    (s : rho (project L S) = rho L) (t : rho (project L T) = rho L) : rho L ≤ 1 := by
  let f : T → ↥Sᶜ := fun i ↦ ⟨i.val,Set.disjoint_right.mp free.1 i.property⟩
  have inj : Injective f := fun _ _ h ↦ Subtype.ext (congrArg (Subtype.val : ↥Sᶜ → E) h)
  let H := sectionSpace L Sᶜ
  have one : rho H = 1 := rho_section_compl_eq_one_of_project_eq _ _ s
  have sat : modTwo H = sectionSpace (modTwo L) Sᶜ := by
    apply (modTwo_sectionSpace_eq_iff _ _).mpr
    rw [compl_compl]
    exact (project_of_rho_eq _ _ s).1
  obtain ⟨bound,le⟩ := copies_le H inj
  have all : modTwo (project L T) ≤ copies (modTwo H) f := by
    rw [← (project_of_rho_eq _ _ t).1,sat]
    rintro _ ⟨z,hz,rfl⟩
    obtain ⟨y,hy,zero,same⟩ := free.2 z hz
    refine ⟨_,mem_sectionSpace.mpr ⟨y,hy,?_,rfl⟩,funext fun i ↦ same i.property⟩
    rw [compl_compl]
    exact funext fun i ↦ zero i.property
  have sub : copies H f ≤ project L T := by
    rintro _ ⟨_,hy,rfl⟩
    obtain ⟨z,hz,_,rfl⟩ := mem_sectionSpace.mp hy
    exact ⟨z,hz,rfl⟩
  have rank := Submodule.finrank_mono (all.trans le)
  rw [finrank_modTwo,finrank_modTwo] at rank
  have eq := Submodule.eq_of_le_of_finrank_eq sub (le_antisymm (Submodule.finrank_mono sub) rank)
  rwa [eq,t,one] at bound

theorem Independent.decrease (free : Independent W S T)
    (short : modTwo L ≤ W) (more : modTwo L ≠ W ∨ 1 < rho L) :
    cost (project L S) (project W S) < cost L W ∨
    cost (project L T) (project W T) < cost L W := by
  by_cases eq : modTwo L = W
  · subst W
    by_cases s : rho (project L S) < rho L
    · exact .inl (decreases (.inl s))
    by_cases t : rho (project L T) < rho L
    · exact .inr (decreases (.inl t))
    have one := free.cap (le_antisymm (rho_project_le _ _) (not_lt.mp s))
      (le_antisymm (rho_project_le _ _) (not_lt.mp t))
    simp [not_lt.mpr one] at more
  have miss : ¬ W ≤ modTwo L := fun h ↦ eq (le_antisymm short h)
  obtain ⟨z,hz,no⟩ := Set.not_subset.mp miss
  obtain ⟨y,hy,zero,same⟩ := free.2 z hz
  by_cases inside : y ∈ modTwo L
  · right
    apply decreases
    right
    rw [codimSum_comm,codimSum_comm (modTwo L)]
    exact smaller hz no ⟨y,inside,same⟩
  left
  apply decreases
  right
  rw [codimSum_comm,codimSum_comm (modTwo L)]
  exact smaller hy inside ⟨0,Submodule.zero_mem _,zero.symm⟩

end Subwall

end GroupOptimization.GeneralDeltaIP.Paper.S3
