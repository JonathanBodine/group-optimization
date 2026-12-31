import GeneralDeltaChallenges.CliqueLift
import GeneralDeltaIP.BlockChoose.Results
import GeneralDeltaIP.Cap.Descent
import GeneralDeltaIP.Saturation.Projection
import GeneralDeltaIP.Replication.Spectrum

/-! # Lifting a binary projection at the original cap

Pin coordinates forming a basis for the words supported on the discarded
shore. This leaves every binary reading available and removes precisely
the excess dimension before passing to the rational projection.
-/

namespace GroupOptimization.GeneralDeltaIP.Clique.Lifting

open Binary Block Cap Saturation Replication Module
open scoped Classical

variable {ι κ : Type} [Fintype ι]

theorem read_le [Fintype κ] (L : Submodule ℚ (ι → ℚ)) (f : κ → ι) :
    rho (copies L f) ≤ rho L := by
  let g : κ → Set.range f := fun j ↦ ⟨f j,j,rfl⟩
  have surj : Function.Surjective g := by
    rintro ⟨_,j,rfl⟩
    exact ⟨j,rfl⟩
  have eq : copies (project L (Set.range f)) g = copies L f := by
    rw [copies,project,← Submodule.map_comp]
    rfl
  rw [← eq,rho_copies surj]
  exact rho_project_le _ _

variable {U : Submodule (ZMod 2) (ι → ZMod 2)} {I S : Set ι}

omit [Fintype ι] in
theorem full (sub : I ⊆ Sᶜ) (priv : Private U Sᶜ I) : project U I = ⊤ := by
  apply top_unique
  intro y _
  obtain ⟨x,_,hx⟩ := exists_zero_extension I y
  obtain ⟨z,hz,_,eq⟩ := (priv x).exists
  exact mem_project.mpr ⟨z,hz,funext fun i ↦
    (eq i ⟨sub i.property,i.property⟩).trans (congrFun hx i)⟩

theorem rank (sub : I ⊆ Sᶜ) (priv : Private U Sᶜ I) :
    finrank (ZMod 2) (sectionSpace U Iᶜ) = finrank (ZMod 2) (project U S) := by
  have h := finrank_sectionSpace_add_finrank_project U Iᶜ
  have h' := finrank_sectionSpace_add_finrank_project U Sᶜ
  have card := priv.card
  rw [Set.inter_eq_self_of_subset_right sub,Nat.card_eq_fintype_card] at card
  rw [compl_compl,full sub priv,finrank_top,finrank_pi] at h
  rw [compl_compl] at h'
  omega

theorem projection (L : Submodule ℚ (ι → ℚ)) (S : Set ι) [Fintype S] :
    ∃ M : Submodule ℚ (S → ℚ), rho M ≤ rho L ∧ modTwo M = project (modTwo L) S := by
  obtain ⟨I,sub,priv⟩ := choose_eq (modTwo L) Sᶜ
  let f : S → ↥(Iᶜ : Set ι) := fun i ↦ ⟨i,fun hi ↦ sub hi i.property⟩
  have reduction : modTwo (sectionSpace L Iᶜ) = sectionSpace (modTwo L) Iᶜ := by
    rw [modTwo_sectionSpace_eq_iff,compl_compl]
    exact le_antisymm (project_modTwo_le L I) (by rw [full sub priv]; exact le_top)
  refine ⟨copies (sectionSpace L Iᶜ) f,(read_le _ _).trans (rho_section_le _ _),?_⟩
  symm
  apply Submodule.eq_of_le_of_finrank_le
  · refine le_trans ?_ (copies_modTwo_le f (sectionSpace L Iᶜ))
    rw [reduction]
    rintro _ ⟨x,hx,rfl⟩
    obtain ⟨z,hz,supp,eq⟩ := (priv x).exists
    have zero : restrictCoords (ZMod 2) (Iᶜ)ᶜ (x - z) = 0 := by
      rw [compl_compl]
      exact funext fun i ↦ sub_eq_zero.mpr (eq _ ⟨sub i.property,i.property⟩).symm
    refine mem_copies.mpr ⟨_,mem_sectionSpace.mpr
      ⟨x-z,(modTwo L).sub_mem hx hz,zero,rfl⟩,?_⟩
    funext i
    have zi : z i = 0 := by_contra fun ne ↦ supp ne i.property
    exact (congrArg (x i - ·) zi).trans (sub_zero _)
  rw [finrank_modTwo,← rank sub priv,← reduction,finrank_modTwo]
  exact Submodule.finrank_map_le _ _

end GroupOptimization.GeneralDeltaIP.Clique.Lifting
