import GroupOptimization.DeltaModularIP.LabelsOfWordsAfterBoundedDeletion.UnbalancedCyclesFromReturns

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

lemma anchoredFenceFromMarkedPathExplicit_aux_return (hH : Loopless H)
    (hp : H.PackingAtMost q) (R : Fin k → Path (cover H))
    (hR : ∀ i, MateFree (R i).states)
    (dis : Pairwise fun i j ↦ DisjointOver (R i).states (R j).states)
    (S : Fin k → Set (State V)) (sub : ∀ i, S i ⊆ (R i).states)
    (T : Fin k → Path (anchoredFenceFromMarkedPathExplicit_aux_exterior H (⋃ i, (R i).states)))
    (rep : ∀ i, Representative (T i) (S i))
    (sep : Pairwise fun i j ↦ DisjointOver (T i).states (T j).states) : k ≤ q := by
  let U := fun i ↦ simultaneousRepresentatives_aux_full (T i)
  have hret (i) : Representative (U i) (R i).states := by
    obtain ⟨free,hx,y,hy,e⟩ := rep i
    exact ⟨free,sub _ hx,y,sub _ hy,e⟩
  have ends (i) : {(U i).first.1, (U i).last.1} ⊆ (R i).vertices ∩ (U i).vertices := by
    obtain ⟨_,hx,y,hy,e⟩ := hret i
    rintro v (rfl|hv)
    · exact ⟨⟨_,hx,rfl⟩,⟨_,Set.mem_range_self 0,rfl⟩⟩
    · obtain rfl := Set.mem_singleton_iff.mp hv
      exact ⟨⟨y,hy,show (mate y).1 = _ from congrArg Prod.fst e⟩,
        ⟨_,Set.mem_range_self (Fin.last _),rfl⟩⟩
  have contact (i j) : (R j).vertices ∩ (U i).vertices ⊆ {(U i).first.1, (U i).last.1} := by
    rintro v ⟨⟨y,hy,he⟩,⟨x,⟨l,rfl⟩,rfl⟩⟩
    have onR : y ∈ ⋃ j, (R j).states := Set.mem_iUnion.mpr ⟨j,hy⟩
    rcases mateOrbits_aux_pair he with rfl | rfl
    · have start : l = 0 := by
        by_contra ne
        have nz : l.val ≠ 0 := fun h ↦ ne (Fin.ext h)
        let a : Fin (U i).length := ⟨l.val-1,by omega⟩
        have eq : a.succ = l := Fin.ext (by simp only [a,Fin.val_succ]; omega)
        exact ((T i).inside.2 a).2.2 (eq.symm ▸ onR)
      subst l
      exact Or.inl rfl
    · have stop : l = Fin.last (U i).length := by
        by_contra ne
        have lt : l.val ≠ (U i).length := fun h ↦ ne (Fin.ext h)
        let a : Fin (U i).length := ⟨l.val,by omega⟩
        have eq : a.castSucc = l := Fin.ext rfl
        exact ((T i).inside.2 a).2.1 (eq.symm ▸ onR)
      subst l
      exact Or.inr rfl
  have apart : Pairwise fun i j ↦ Disjoint ((R i).vertices ∪ (U i).vertices)
      ((R j).vertices ∪ (U j).vertices) := by
    intro i j ne
    apply Set.disjoint_left.mpr
    rintro v (r|t) (r'|t')
    · exact Set.disjoint_left.mp (dis ne) r r'
    · exact Set.disjoint_left.mp (dis ne) r (ends j (contact j i ⟨r,t'⟩)).1
    · exact Set.disjoint_left.mp (dis ne) (ends i (contact i j ⟨r',t⟩)).1 r'
    · exact Set.disjoint_left.mp (sep ne) t t'
  obtain ⟨C,hc,neg⟩ := unbalancedCyclesFromReturns hH R U hR hret apart
    (fun i ↦ Set.Subset.antisymm (contact i i) (ends i))
  by_contra! gt
  let e := Fin.castLEEmb (show q+1 ≤ k from gt)
  exact hp ⟨C ∘ e,fun i ↦ (neg _).1,fun i j ne ↦ hc (e.injective.ne ne)⟩

end
end GroupOptimization.DeltaModularIP.Words
end
