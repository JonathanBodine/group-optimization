import GeneralDeltaChallenges.CliqueBranches

/-! # Assigning incidence centers to disjoint classes -/

namespace GroupOptimization.GeneralDeltaIP.Clique.Branches

open Function

variable {M C : Type} {n : ℕ} {T : C → Set M} {p : M → M} {s : Fin n → M}
    {t : Edge n → C} {i j : Fin n} {c : C}

def Heavy (T : C → Set M) (p : M → M) (s : Fin n → M) (i : Fin n) (c : C) :=
  ∃ x ∈ T c, ∃ y ∈ T c, x ≠ y ∧ p x = s i ∧ p y = s i

/-- First reserve centers that join two contacts in one class. Of the
remaining centers, use those assigned to a clique edge at its first end. -/
def Own (T : C → Set M) (p : M → M) (s : Fin n → M) (t : Edge n → C)
    (i : Fin n) (c : C) :=
  Heavy T p s i c ∨ ((∀ j, ¬ Heavy T p s j c) ∧ (∃ x ∈ T c, p x = s i) ∧
    ∃ e, t e = c ∧ e.val.1 = i)

def branch (T : C → Set M) (p : M → M) (s : Fin n → M) (t : Edge n → C)
    (i : Fin n) : Set (M ⊕ C) :=
  {v | Sum.elim (fun x ↦ p x = s i) (Own T p s t i) v}

theorem Own.hit (h : Own T p s t i c) : ∃ x ∈ T c, p x = s i := by
  rcases h with ⟨x,hx,_,_,_,px,_⟩|h
  · exact ⟨x,hx,px⟩
  exact h.2.1

variable [Fintype M]

/-- Any two other distinct contacts must include a member of the class. -/
theorem Heavy.meet (h : Heavy T p s i c) (size : (T c).ncard ≤ 3)
    {a b : M} (ha : a ∈ T c) (hb : b ∈ T c) (ne : a ≠ b) :
    p a = s i ∨ p b = s i := by
  obtain ⟨x,hx,y,hy,xy,px,py⟩ := h
  by_contra! none
  have dis : Disjoint ({a,b} : Set M) {x,y} := by
    apply Set.disjoint_left.mpr
    rintro v (rfl|rfl) (rfl|rfl) <;> tauto
  have sub : ({a,b} : Set M) ∪ {x,y} ⊆ T c := by
    rintro v ((rfl|rfl)|(rfl|rfl)) <;> assumption
  have count := (Set.ncard_le_ncard sub).trans size
  rw [Set.ncard_union_eq dis,Set.ncard_pair ne,Set.ncard_pair xy] at count
  contradiction

theorem Own.unique (h : Own T p s t i c) (k : Own T p s t j c)
    (size : (T c).ncard ≤ 3) (sep : Injective s) (labels : Injective t) : i = j := by
  rcases h with h|h <;> rcases k with k|k
  · obtain ⟨x,hx,y,hy,ne,px,py⟩ := h
    rcases k.meet size hx hy ne with eq|eq
    · exact sep (px.symm.trans eq)
    exact sep (py.symm.trans eq)
  · exact (k.1 _ h).elim
  · exact (h.1 _ k).elim
  obtain ⟨e,he,rfl⟩ := h.2.2
  obtain ⟨f,hf,rfl⟩ := k.2.2
  rw [labels (he.trans hf.symm)]

theorem covers (sep : Injective s) (e : Edge n) (size : (T (t e)).ncard ≤ 3)
    {a b : M} (ha : a ∈ T (t e)) (hb : b ∈ T (t e))
    (pa : p a = s e.val.1) (pb : p b = s e.val.2) :
    Own T p s t e.val.1 (t e) ∨ Own T p s t e.val.2 (t e) := by
  by_cases h : ∃ i, Heavy T p s i (t e)
  · obtain ⟨i,hi⟩ := h
    have ne : a ≠ b := fun eq ↦ e.property.ne (sep (pa.symm.trans (eq.symm ▸ pb)))
    rcases hi.meet size ha hb ne with eq|eq
    · exact .inl (.inl ((sep (pa.symm.trans eq)).symm ▸ hi))
    exact .inr (.inl ((sep (pb.symm.trans eq)).symm ▸ hi))
  exact .inl (.inr ⟨fun i hi ↦ h ⟨i,hi⟩,⟨a,ha,pa⟩,e,rfl,rfl⟩)

theorem apart (size : ∀ c, (T c).ncard ≤ 3) (sep : Injective s) (labels : Injective t) :
    Pairwise (fun i j ↦ Disjoint (branch T p s t i) (branch T p s t j)) := by
  intro i j ne
  apply Set.disjoint_left.mpr
  rintro (x|c) hi hj
  · exact ne (sep ((show p x = s i from hi).symm.trans hj))
  exact ne (Own.unique hi hj (size c) sep labels)

end GroupOptimization.GeneralDeltaIP.Clique.Branches
