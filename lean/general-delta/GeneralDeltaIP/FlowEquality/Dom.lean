import GeneralDeltaChallenges.FlowEqualityDom
import GeneralDeltaIP.FlowEquality.Access

/-! # Laminarity of dominated regions -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Flow.Equality

open DirectedPaths Finset
open scoped Classical

variable {U : Type} [DecidableEq U] {D : Digraph U} {S X : Finset U} {a b x y : U}

theorem Dom.prev (h : Dom D S X a y) (u : Access D S X x) (e : D.Adj x y) (ne : y ≠ a) :
    Dom D S X a x :=
  ⟨u,fun t ↦ h.2 (.step t e (fun m ↦ h.1.out ((mem_insert.mp m).resolve_left ne)))⟩

theorem Dom.root (h : Dom D S X a y) : Access D S X a := by
  by_contra no
  apply h.2
  have t (i) (m : i ∈ ({a} : Finset U)) : ¬Access D S X i := (mem_singleton.mp m).symm ▸ no
  simpa [union_comm] using h.1.avoid t

theorem Dom.chain (xdom : Dom D S X a x) (ydom : Dom D S X b x) :
    Dom D S X a b ∨ Dom D S X b a := by
  have h := xdom.1
  induction h with
  | @start x s out =>
    by_cases eq : x = a
    · exact Or.inr (eq ▸ ydom)
    exact (xdom.2 (.start s (by simp [eq,out]))).elim
  | @step x y h e out ih =>
    by_cases ea : y = a
    · exact Or.inr (ea ▸ ydom)
    by_cases eb : y = b
    · exact Or.inl (eb ▸ xdom)
    exact ih (xdom.prev h e ea) (ydom.prev h e eb)

theorem Dom.trans (ab : Dom D S X a b) (by' : Dom D S X b y) : Dom D S X a y := by
  refine ⟨by'.1,fun reach ↦ by'.2 ?_⟩
  clear by'
  induction reach with
  | @start x s out =>
    refine .start s (fun m ↦ ?_)
    exact (mem_insert.mp m).elim (fun eq ↦ ab.2 (eq ▸ Access.start s out))
      (fun h ↦ out (mem_insert_of_mem h))
  | @step x y h e out ih =>
    refine .step ih e (fun m ↦ ?_)
    exact (mem_insert.mp m).elim (fun eq ↦ ab.2 (eq ▸ Access.step h e out))
      (fun t ↦ out (mem_insert_of_mem t))

private theorem pair_order (h : Access D S X x) (ne : a ≠ b) :
    Access D S (insert b X) a ∨ Access D S (insert a X) b ∨
      (Access D S (insert a X) x ∧ Access D S (insert b X) x) := by
  induction h with
  | @start x s out =>
    by_cases e : x = a
    · subst x; exact Or.inl (.start s (by simp [out,ne]))
    by_cases f : x = b
    · subst x; exact Or.inr (Or.inl (.start s (by simp [out,Ne.symm ne])))
    exact Or.inr (Or.inr ⟨.start s (by simp [e,out]),.start s (by simp [f,out])⟩)
  | @step x y _ edge out ih =>
    rcases ih with i|i|⟨u,v⟩
    · exact Or.inl i
    · exact Or.inr (Or.inl i)
    by_cases e : y = a
    · subst y; exact Or.inl (.step v edge (by simp [out,ne]))
    by_cases f : y = b
    · subst y; exact Or.inr (Or.inl (.step u edge (by simp [out,Ne.symm ne])))
    exact Or.inr (Or.inr ⟨.step u edge (by simp [e,out]),.step v edge (by simp [f,out])⟩)

theorem Dom.antisymm (ab : Dom D S X a b) (ba : Dom D S X b a) : a = b := by
  by_contra ne
  rcases pair_order ab.1 ne with t|t|t
  · exact ba.2 t
  · exact ab.2 t
  exact ab.2 t.1

theorem Dom.self (h : Access D S X a) : Dom D S X a a :=
  ⟨h,fun p ↦ p.out (mem_insert_self ..)⟩

def topDom (D : Digraph U) (S X W : Finset U) :=
  W.filter fun a ↦ ∀ b ∈ W, Dom D S X b a → b = a


theorem mem_topDom {W : Finset U} :
    a ∈ topDom D S X W ↔ a ∈ W ∧ ∀ b ∈ W, Dom D S X b a → b = a := mem_filter

theorem topDom_covers [Fintype U] {W : Finset U} (m : a ∈ W) (h : Access D S X a) :
    ∃ b ∈ topDom D S X W, Dom D S X b a := by
  let T := W.filter fun b ↦ Dom D S X b a
  let L := fun b ↦ univ.filter fun v ↦ Dom D S X b v
  obtain ⟨b,hb,max⟩ := exists_max_image T (fun u ↦ (L u).card)
    ⟨a,mem_filter.mpr ⟨m,.self h⟩⟩
  obtain ⟨mem,dom⟩ := mem_filter.mp hb
  refine ⟨b,mem_topDom.mpr ⟨mem,?_⟩,dom⟩
  intro c hc cb
  have cm : c ∈ T := mem_filter.mpr ⟨hc,cb.trans dom⟩
  have sub : L b ⊆ L c := fun x e ↦ mem_filter.mpr
    ⟨mem_univ _,cb.trans (mem_filter.mp e).2⟩
  have eq := eq_of_subset_of_card_le sub (max c cm)
  have mc : c ∈ L c := mem_filter.mpr ⟨mem_univ _,.self cb.root⟩
  rw [← eq] at mc
  exact cb.antisymm (mem_filter.mp mc).2

theorem topDom_unique {W : Finset U} (ma : a ∈ topDom D S X W)
    (mb : b ∈ topDom D S X W) (ha : Dom D S X a x) (hb : Dom D S X b x) : a = b := by
  rcases ha.chain hb with t|t
  · exact (mem_filter.mp mb).2 _ (mem_filter.mp ma).1 t
  exact ((mem_filter.mp ma).2 _ (mem_filter.mp mb).1 t).symm

end GroupOptimization.GeneralDeltaIP.Flow.Equality
