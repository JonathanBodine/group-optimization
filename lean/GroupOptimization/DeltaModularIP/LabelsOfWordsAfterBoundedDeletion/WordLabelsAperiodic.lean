import GroupOptimization.DeltaModularIP.LabelsOfWordsAfterBoundedDeletion.WordLabelsAperiodicHelpers

noncomputable section

namespace GroupOptimization.DeltaModularIP.Words

open SignedGraph
open scoped Classical

variable {V E U G : Type} {H : SignedGraph V E} {a b n k : ℕ}

variable {Ψ : Subgraph H}

variable {q d b₀ r₀ : ℕ} {η : ℝ}

/-! ## Statements -/

section

variable [Fintype V] [Fintype E] [AddCommGroup G] [Fintype G]

variable {A : Finset V} {Ω : Finset V → Set (State V)} {M : Path (cover H)}

open private LinkedFence.join LinkedFence.join_start LinkedFence.join_finish from GroupOptimization.EP.WellLinkedFence
open Shared
open private Flow.MarkIntervals.divide Flow.MarkIntervals.charge from GroupOptimization.DeltaModularIP.Shared.Flow.ForcedBoard

/-! ## K.9. Proof of Theorem 13.4(i) -/

variable {γ : E → G} {𝓢₀ : Set G} {cStar F : ℕ}

/-- Section K.9, Theorem 13.4(i), (c) (Aperiodicity). Under the cost bounds, the set
of word labels has no nonzero translation period. -/
theorem wordLabelsAperiodic (h : LargeCost H γ q 𝓢₀ cStar F) :
    ∀ y : G, (fun x ↦ x + y) '' 𝓢₀ = 𝓢₀ → y = 0 := by
  intro y hy
  by_contra hn
  let N := AddSubgroup.zmultiples y
  let π := QuotientAddGroup.mk' N
  let δ := π ∘ γ
  have low := (h.bounds.2.2.2 y hn (𝓢 H δ Set.univ) (Or.inl rfl))
    H δ ⟨h.member.1,h.member.2.1,rfl⟩
  obtain ⟨Y,hY,eq⟩ := wordLabelsAfterDeletion_aux_witness H δ low
  have budget := hY.trans h.budget
  let D := surviving H Y
  have im : (𝓗 H γ D).map π = 𝓗 H δ D := by
    rw [𝓗, AddMonoidHom.map_closure, 𝓗]
    congr 1
    ext g
    constructor
    · rintro ⟨_,⟨C,hc,rfl⟩,rfl⟩
      exact ⟨C,hc,(map_sum π (fun i ↦ γ (C.edge i)) Finset.univ).symm⟩
    · rintro ⟨C,hc,rfl⟩
      exact ⟨_,⟨C,hc,rfl⟩,map_sum π (fun i ↦ γ (C.edge i)) Finset.univ⟩
  have full : ∀ g : G, ∃ x ∈ 𝓢₀, π x = π g := by
    intro g
    have mem : π g ∈ 𝓗 H δ D := by
      rw [← im, show 𝓗 H γ D = ⊤ from cycleLabelsAfterDeletion h Y budget]
      exact ⟨g,AddSubgroup.mem_top _,rfl⟩
    change π g ∈ (𝓗 H δ (surviving H Y) : Set _) at mem
    rw [← eq] at mem
    rw [← wordLabelsAfterDeletion h Y budget]
    rcases mem with zero | ⟨W,sub,hw,he⟩
    · exact ⟨0,Or.inl rfl,(map_zero π).trans zero.symm⟩
    · exact ⟨_,Or.inr ⟨W,sub,hw,rfl⟩,(map_sum π γ _).trans he⟩
  let K : AddSubgroup G := {
    carrier := {z | ∀ g, g ∈ 𝓢₀ ↔ g + z ∈ 𝓢₀}
    zero_mem' := by simp
    add_mem' := by
      intro a b ha hb g
      rw [← add_assoc]
      exact (ha g).trans (hb _)
    neg_mem' := by
      intro a ha g
      simpa using (ha (g + -a)).symm }
  have le : N ≤ K := by
    apply AddSubgroup.zmultiples_le.mpr
    intro g
    constructor
    · intro hg
      exact hy ▸ (show g + y ∈ (fun x ↦ x + y) '' 𝓢₀ from ⟨_,hg,rfl⟩)
    · intro hg
      obtain ⟨x,hx,hxy⟩ := (show g + y ∈ (fun x ↦ x + y) '' 𝓢₀ by rw [hy]; exact hg)
      exact add_right_cancel hxy ▸ hx
  apply h.proper
  apply Set.eq_univ_of_forall
  intro g
  obtain ⟨x,hx,e⟩ := full g
  have per : -x + g ∈ K := le (QuotientAddGroup.eq.mp e)
  simpa using (per x).mp hx

end
end GroupOptimization.DeltaModularIP.Words
end
