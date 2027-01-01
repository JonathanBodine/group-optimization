import GeneralDeltaIP.AstraDisk.DiskPlan

/-! # Ordered disjoint arcs meeting only at consecutive contacts -/

set_option autoImplicit false
noncomputable section
namespace GroupOptimization.GeneralDeltaIP.Astra.Disk

open Set Function Relations
open scoped Classical

namespace Book

variable {m : ℕ} {p : Fin (m+1) → Sphere} {K : Fin (m+1) → Set Sphere}
    {C U D : Set Sphere} {i j : Fin (m+1)} {z : Sphere}

structure Necklace (p : Fin (m+1) → Sphere) (K : Fin (m+1) → Set Sphere)
    (C : Set Sphere) : Prop where
  points : Injective p
  arc : ∀ i, Arc (p i) (p (finRotate _ i)) (K i)
  touch : ∀ i j, p j ∈ K i → j = i ∨ j = finRotate _ i
  meet : ∀ i j, i ≠ j → K i ∩ K j ⊆ range p
  all : C = ⋃ i, K i
  omitPoint : ∃ x, x ∉ C

def chainTo (K : Fin (m+1) → Set Sphere) (i : Fin (m+1)) :=
  ⋃ j ∈ {j | j < i}, K j

lemma Necklace.sub (h : Necklace p K C) (i) : K i ⊆ C := by
  rw [h.all]
  exact subset_iUnion _ _

lemma Necklace.onArc (h : Necklace p K C) (i) : p i ∈ C := h.sub i (h.arc i).left

lemma before (l : i < j) : finRotate _ i ≤ j := by
  cases i using Fin.lastCases with
  | last => exact (l.not_ge (Fin.le_last _)).elim
  | cast k =>
    rw [show finRotate _ k.castSucc = k.succ by simp]
    exact Nat.succ_le_of_lt l

lemma Necklace.chain (h : Necklace p K C) (i) (hi : 0 < i) :
    Arc (p 0) (p i) (chainTo K i) := by
  induction i using Fin.induction with
  | zero => exact (lt_irrefl _ hi).elim
  | succ i ih =>
    have eq : chainTo K i.succ = chainTo K i.castSucc ∪ K i.castSucc := by
      ext z
      simp only [chainTo,mem_iUnion,mem_ofPred_eq,exists_prop,mem_union]
      constructor
      · rintro ⟨j,l,m⟩
        rcases lt_or_eq_of_le (show j ≤ i.castSucc from Nat.le_of_lt_succ l) with e|rfl
        · exact .inl ⟨j,e,m⟩
        exact .inr m
      rintro (⟨j,l,m⟩|m)
      · exact ⟨j,l.trans Fin.castSucc_lt_succ,m⟩
      exact ⟨_,Fin.castSucc_lt_succ,m⟩
    have a : Arc (p i.castSucc) (p i.succ) (K i.castSucc) := by simpa using h.arc i.castSucc
    rw [eq]
    by_cases k : 0 < i.castSucc
    case neg =>
      have zero : i.castSucc = 0 := le_antisymm (le_of_not_gt k) (Fin.zero_le _)
      have empty : chainTo K 0 = ∅ := by ext; simp [chainTo]
      rw [zero,empty,empty_union]
      rw [zero] at a
      exact a
    refine (ih k).concatenate a ?_ ?_
    · intro z m l
      obtain ⟨j,b,m⟩ := mem_iUnion₂.mp m
      change j < i.castSucc at b
      obtain ⟨u,rfl⟩ := h.meet _ _ b.ne ⟨m,l⟩
      rcases h.touch i.castSucc u l with rfl|v
      · rfl
      have ub : u ≤ i.castSucc := (h.touch j u m).elim
        (fun r ↦ r.symm ▸ b.le) (fun r ↦ r.symm ▸ before b)
      rw [v,show finRotate _ i.castSucc = i.succ by simp] at ub
      exact (Fin.castSucc_lt_succ.not_ge ub).elim
    obtain ⟨x,m⟩ := h.omitPoint
    rw [← eq]
    exact ⟨x,fun g ↦ by obtain ⟨j,_,l⟩ := mem_iUnion₂.mp g; exact m (h.sub j l)⟩

lemma Necklace.jordan (h : Necklace p K C) : Jordan C := by
  let t := Fin.last m
  have ht : 0 < t := by
    by_contra off
    have e : t = 0 := le_antisymm (le_of_not_gt off) (Fin.zero_le _)
    have eq : t = finRotate _ t := by rw [show finRotate _ t = 0 by simp [t]]; exact e
    exact (h.arc t).ne (congrArg p eq)
  have arc : Arc (p 0) (p t) (K t) := by simpa [t] using (h.arc t).reverse
  have eq : C = chainTo K t ∪ K t := by
    refine Subset.antisymm ?_ (union_subset ?_ (h.sub t))
    · intro z m
      obtain ⟨i,l⟩ := mem_iUnion.mp (h.all.le m)
      rcases lt_or_eq_of_le (Fin.le_last i) with k|rfl
      · exact .inl (mem_iUnion₂.mpr ⟨i,k,l⟩)
      exact .inr l
    exact iUnion₂_subset fun i _ ↦ h.sub i
  rw [eq]
  refine (h.chain _ ht).join arc (Subset.antisymm ?_ ?_) (eq ▸ h.omitPoint)
  · rintro z ⟨m,l⟩
    obtain ⟨i,k,m⟩ := mem_iUnion₂.mp m
    obtain ⟨u,rfl⟩ := h.meet i t (ne_of_lt k) ⟨m,l⟩
    rcases h.touch t u l with rfl|k
    · exact .inr rfl
    exact .inl (congrArg p (by simpa [t] using k))
  exact insert_subset ⟨(h.chain _ ht).left,arc.left⟩
    (singleton_subset_iff.mpr ⟨(h.chain _ ht).right,arc.right⟩)

end Book

end GroupOptimization.GeneralDeltaIP.Astra.Disk
