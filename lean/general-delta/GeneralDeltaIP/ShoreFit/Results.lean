import GeneralDeltaChallenges.ShoreBlocks
import GeneralDeltaIP.Binary.Projection
import GeneralDeltaIP.Replication.Read

/-! A sum of supported extensions realizes each private word on numbered blocks. -/

namespace GroupOptimization.GeneralDeltaIP.Shore

open Finset Binary PortMap Replication

variable {n : ℕ} {S : Family n}

private theorem outside (inj : Function.Injective (physical S)) {i j : Fin n}
    (ne : j ≠ i) (k : Domain S i) : label S i k ∉ S j := by
  intro hit
  have ran : Set.range (label S j) = (S j : Set (Fin n)) :=
    (S j).range_orderEmbOfFin rfl
  obtain ⟨l,eq⟩ := ran.ge hit
  have same : (Sum.inl ⟨j,l⟩ : Cells S) = .inl ⟨i,k⟩ := inj eq
  exact ne (congrArg Sigma.fst (Sum.inl.inj same))

theorem fittedSpace : Fits := by
  intro n S p D L ok e he
  have inj : Function.Injective (physical S) := he ▸ e.symm.injective
  rw [he]
  constructor
  · intro z hz
    have lift (i : Fin n) : ∃ u ∈ L, restrictCoords ℚ (S i : Set (Fin n))ᶜ u = 0 ∧
        ∀ k, u (label S i k) = z (.inl ⟨i,k⟩) := by
      have h := hz.2 i
      rw [(ok i).2.1,DisplayTree.segment,mem_copies] at h
      obtain ⟨x,hx,eq⟩ := h
      obtain ⟨u,hu,zero,rfl⟩ := mem_sectionSpace.mp hx
      exact ⟨u,hu,zero,fun k ↦ congrFun eq k⟩
    choose u hu zero eq using lift
    refine mem_copies.mpr ⟨∑ i, u i,L.sum_mem (fun i _ ↦ hu i),?_⟩
    funext c
    rcases c with ⟨i,k⟩ | y
    · simp only [read_apply,Finset.sum_apply]
      rw [sum_eq_single i]
      · exact eq i k
      · intro j _ ne
        exact congrFun (zero j) ⟨label S i k,outside inj ne k⟩
      simp
    exact Empty.elim y
  intro z hz i
  obtain ⟨u,hu,rfl⟩ := mem_copies.mp hz
  rw [(ok i).2.2,DisplayTree.segment,mem_copies]
  exact ⟨_,mem_project.mpr ⟨u,hu,rfl⟩,rfl⟩

end GroupOptimization.GeneralDeltaIP.Shore
