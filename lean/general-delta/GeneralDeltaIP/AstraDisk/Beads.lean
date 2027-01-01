import GeneralDeltaIP.AstraDisk.Necklace

/-! # Recovering the cyclic enumeration of the arcs between successive contacts -/

set_option autoImplicit false
noncomputable section
namespace GroupOptimization.GeneralDeltaIP.Astra.Disk

open Set Function Relations
open scoped Classical

namespace Book

variable {m : ℕ} {p : Fin (m+1) → Sphere} {K : Fin (m+1) → Set Sphere}
    {C U D : Set Sphere} {i j : Fin (m+1)} {z : Sphere}

lemma Necklace.ends (h : Necklace p K C) (i) : K i ∩ range p ⊆ {p i,p (finRotate _ i)} := by
  rintro _ ⟨m,⟨j,rfl⟩⟩
  rcases h.touch i j m with rfl|rfl
  · exact .inl rfl
  exact .inr rfl

lemma Necklace.gaps (h : Necklace p K C) (g : Gap (range p) C D) : ∃ i, K i = D := by
  obtain ⟨z,med,no⟩ := g.mid
  obtain ⟨i,l⟩ := mem_iUnion.mp (h.all.le (g.1 med))
  let B := ⋃ j ∈ ({i}ᶜ : Set (Fin (m+1))), K j
  have eq : C = K i ∪ B := by
    rw [h.all]
    refine Subset.antisymm (iUnion_subset fun j ↦ ?_) (union_subset (subset_iUnion _ i)
      (iUnion₂_subset fun j _ ↦ subset_iUnion _ j))
    by_cases eq : j = i
    · exact eq ▸ subset_union_left
    exact fun _ m ↦ Or.inr (mem_iUnion₂.mpr ⟨j,eq,m⟩)
  have closed : IsClosed B := Set.toFinite _ |>.isClosed_biUnion fun j _ ↦ (h.arc j).closed
  have inc : K i ∩ B ⊆ range p := by
    rintro x ⟨u,b⟩
    obtain ⟨j,n,v⟩ := mem_iUnion₂.mp b
    exact h.meet i j (fun k ↦ n k.symm) ⟨u,v⟩
  rw [eq] at g
  rcases g.split (h.arc i).closed closed inc with t|t
  · exact ⟨i,(t.unique (h.arc i) (h.ends i)).symm⟩
  exact (no (inc ⟨l,t.1 med⟩)).elim

lemma Necklace.contacts {x : Fin (m+1) → Plane}
    (h : Necklace (Rings.rimPoint x) K C) (pol : PTrace C) (s : Region Cᶜ U) :
    Rings.Contacts U x := by
  have e := h.jordan.frontier s
  have inj : Injective x := fun _ _ k ↦ h.points (congrArg OnePoint.some k)
  refine ⟨e.symm ▸ pol,e.symm ▸ h.jordan,e.symm ▸ s,inj,?_,?_⟩
  · rw [e]
    exact h.onArc
  rw [e]
  exact fun _ ↦ ⟨K,fun i ↦ ⟨h.sub i,h.arc i,h.ends i⟩,fun _ ↦ h.gaps⟩

end Book

end GroupOptimization.GeneralDeltaIP.Astra.Disk
