import GroupOptimization.GroupConstrainedIP.Lemmas.Routing.Gap

noncomputable section
namespace GroupOptimization.GroupConstrainedIP.Routing

open Finset GainGraphs
open scoped Classical

variable {V E G : Type} [AddCommGroup G] {D : GainMultidigraph V E G}
  {A B I O H J : Finset V} {L M N : Region V E} {w l t : ℕ} {g : E → G} {K : AddSubgroup G}

variable [Fintype G] {X : Finset V} {k : ℕ}

def attainable (D : GainMultidigraph V E G) (U : Region V E) (g : E → G) (A B : Finset V) :=
  univ.filter fun x ↦ Route D U g A B x

@[simp] theorem occurs {x} : x ∈ attainable D L g A B ↔ Route D L g A B x :=
  mem_filter.trans (and_iff_right (mem_univ _))

theorem inside (sub : ∀ e ∈ L.edges, g e ∈ K) :
    attainable D L g A B ⊆ (K : Set G).toFinset := by
  intro x hx
  obtain ⟨T,h,p,rfl⟩ := occurs.mp hx
  exact Set.mem_toFinset.mpr (K.sum_mem (fun e he ↦ sub e (h _ he)))

theorem extend (s : Gap D w L M N H J) (a : Band D w L I H) (b : Band D w M J O)
    (g : E → G) (h : Pick A H t) (y : Pick B O t) :
    (attainable D L g X A).card ≤ (attainable D N g X B).card := by
  obtain ⟨C,hC,z,_,e⟩ := s.next a b g h
  obtain ⟨u,hu⟩ := b.link.can g hC.1 y.1 (hC.2.trans y.2.symm)
  apply (translate (a := z+u) ?_).1
  intro x hx
  rw [← add_assoc,occurs]
  exact e _ _ _ _ (fun _ h ↦ b.out _ (y.1 h)) (occurs.mp hx) hu

variable [Fintype V]

/-- If every gain set at the exit is small, the common subgroup is small too. -/
theorem grow (s : Gap D w L M N H J) (a : Band D w L I H) (b : Band D w M J O)
    (sub : ∀ e ∈ N.edges, g e ∈ K) (hard : Hard D M g K)
    (ht : 0 < t) (hw : t < w) (pos : 0 < k)
    (prev : ∀ A, Pick A H t → k ≤ (attainable D L g X A).card) :
    ∃ B, Pick B O t ∧ min (k+1) (Fintype.card K) ≤ (attainable D N g X B).card := by
  by_cases kk : Fintype.card K ≤ k
  · obtain ⟨A,hA⟩ : ∃ A, Pick A H t := exists_subset_card_eq (by rw [a.size.2];omega)
    obtain ⟨B,hB⟩ : ∃ B, Pick B O t := exists_subset_card_eq (by rw [b.size.2];omega)
    exact ⟨B,hB,(min_le_right _ _).trans (kk.trans ((prev _ hA).trans (extend s a b g hA hB)))⟩
  by_contra! h
  let enter := fun C ↦ univ.filter fun y ↦ y ∈ K ∧ ∀ B, Pick B O t →
    ∀ u, Route D M g C B u → Route D N g X B (y+u)
  have bound (C) (hC : Pick C J t) : k ≤ (enter C).card := by
    obtain ⟨A,hA,z,hz,e⟩ := s.prev a b g hC
    apply (prev _ hA).trans
    apply (translate (a := z) ?_).1
    intro x hx
    have subL : ∀ e ∈ L.edges, g e ∈ K := by
      intro e he
      apply sub
      rw [s.edges]
      exact Or.inl (Or.inl he)
    have xK : x ∈ K := Set.mem_toFinset.mp (inside subL hx)
    exact mem_filter.mpr ⟨mem_univ _,K.add_mem xK (hz _ sub),fun _ hy _ hu ↦
      e _ _ _ _ (fun _ h ↦ b.out _ (hy.1 h)) (occurs.mp hx) hu⟩
  apply kk
  refine stable b.link b.valid b.access hard ht (by rw [b.size.1];exact hw)
    (by rw [b.size.2];exact hw) enter (attainable D N g X) pos bound ?_ ?_ ?_
  · intro B hB;have := h B hB;omega
  · exact fun _ _ _ hy ↦ (mem_filter.mp hy).2.1
  exact fun _ _ _ hB _ hu _ hy ↦ occurs.mpr ((mem_filter.mp hy).2.2 _ hB _ hu)

end GroupOptimization.GroupConstrainedIP.Routing
