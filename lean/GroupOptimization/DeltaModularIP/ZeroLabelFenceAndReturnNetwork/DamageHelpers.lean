import GroupOptimization.DeltaModularIP.ZeroLabelFenceAndReturnNetwork.ThinningToLabelZeroHelpers

noncomputable section

namespace GroupOptimization.DeltaModularIP

open Fence
open GainGraphs hiding Character

/-! ## Statements -/

variable {V E G : Type} [Fintype V] [Fintype E] [AddCommGroup G] [Fintype G]

open SignedGraph
open scoped Classical

section

omit [Fintype V] [Fintype E]

open Finset

variable {H : SignedGraph V E} {Ξ : OneState H} {shape : Shape} {r w : ℕ}
  {p : Parameters G} {F : Grid Ξ shape r w} {Z : Zone p r shape}

theorem damage_aux_clean (F : Grid Ξ shape r w) (X : Finset V)
    {I : Type} (c : Cell r w → I) : CleanLines F X c := by
  intro i hi
  have safe (a : Atom V r w) (ha : a ∈ F.atoms) (hc : i ∈ incident c a) :
      Disjoint a.vertices (X : Set V) :=
    Set.disjoint_left.mpr fun x hx hy ↦ hi ⟨a, ha, ⟨x, hx, hy⟩, hc⟩
  have cross (u) (hu : c u = i) (x) (hx : x ∈ sites (F.ξ u)) : x.1 ∉ X := by
    have hn (h : x = (F.ξ u).start ∨ x = (F.ξ u).finish) : x.1 ∉ X := by
      apply Set.disjoint_left.mp (safe ⟨u,u,{x.1}⟩
        ⟨Set.singleton_nonempty _, .inl ⟨u, ?_⟩⟩ (by simp [incident, hu])) (Set.mem_singleton _)
      rcases h with rfl | rfl
      · exact .inl rfl
      · exact .inr (.inl rfl)
    by_cases h : x ∈ ({(F.ξ u).start, (F.ξ u).finish} : Set _)
    · exact hn h
    have hm : x.1 ∈ Prod.fst '' interior (F.ξ u) := ⟨x, ⟨hx, h⟩, rfl⟩
    exact Set.disjoint_left.mp (safe ⟨u,u,_⟩ ⟨⟨_, hm⟩, .inl ⟨u, .inr (.inr rfl)⟩⟩
      (by simp [incident, hu])) hm
  refine ⟨safe, ?_⟩
  rintro x (⟨u, hu, hx⟩ | ⟨d, hs, ht, hx⟩)
  · exact cross u hu x hx
  by_cases h : x ∈ ({(F.gap d).start, (F.gap d).finish} : Set _)
  · rcases h with h | h
    · rw [h, (F.links d).2.2.1]
      exact cross _ hs _ (marking_aux_finish _)
    · rw [Set.mem_singleton_iff.mp h, (F.links d).2.2.2]
      exact cross _ ht _ List.mem_cons_self
  have hm : x.1 ∈ Prod.fst '' interior (F.gap d) := ⟨x, ⟨hx, h⟩, rfl⟩
  exact Set.disjoint_left.mp (safe ⟨d.src,d.dst,_⟩ ⟨⟨_, hm⟩, .inr ⟨d,rfl⟩⟩
    (.inl (Eq.symm hs))) hm

end
end GroupOptimization.DeltaModularIP
end
