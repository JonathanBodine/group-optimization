import GeneralDeltaIP.Paper3.KpToggleSwitch

/-!
# Merging noninterfering territory choices into a spanning complete model
-/

noncomputable section

set_option autoImplicit false

namespace GroupOptimization.GeneralDeltaIP.Paper.S3

namespace Kp.Toggle

open Signed Routing Function
open Module (finrank)
open scoped Classical


theorem glue {V I : Type} {G : Net V} {B : Set V} (ne : B.Nonempty)
    (c : Connected G B) (D : I → Set V) (p : I → Prop)
    (conn : ∀ i, p i → Connected G (B ∪ D i)) :
    Connected G (B ∪ {x | ∃ i, p i ∧ x ∈ D i}) := by
  let T := B ∪ {x | ∃ i, p i ∧ x ∈ D i}
  obtain ⟨z,hz⟩ := ne
  have all (x) (hx : x ∈ T) : Signed.Joined G T z x := by
    rcases hx with h|⟨i,hi,h⟩
    · exact (c z hz x h).mono Set.subset_union_left
    apply (conn i hi z (.inl hz) x (.inr h)).mono
    exact Set.union_subset Set.subset_union_left (fun _ hu ↦ .inr ⟨i,hi,hu⟩)
  exact fun a ha b hb ↦ (all _ ha).symm.trans (all _ hb)

namespace Merge

variable {V I J : Type} [Fintype V] {G : Net V} {C : (I ⊕ J) → Set V}
    {W : I → V → ZMod 2} (s : ∀ i, Switch G C i (W i)) (S : Finset I)

/-- After the merge a spare remains in place and an unselected anchor
belongs in its entirety to its own home. -/
def park : I ⊕ J → J := Sum.elim (fun i ↦ (s i).home) id

def target (i : I) := park s (s i).away

theorem different (inj : Injective fun i ↦ (s i).home) (i : I) :
    (s i).home ≠ target s i := by
  intro e
  unfold target at e
  cases h : (s i).away with
  | inl a =>
    rw [h] at e
    exact (s i).source_ne (h.trans (congrArg Sum.inl (inj e).symm))
  | inr j =>
    rw [h] at e
    exact (s i).home_ne (h.trans (congrArg Sum.inr e.symm))

def safe := ∀ a ∈ S, ∀ b ∈ S, (s a).home ≠ target s b

def active (i : I) :=
  i ∈ S ∧ weight (W i) (C (.inr (s i).home) ∪ C (.inl i)) = 0

def keep (i : I) := if active s S i then (s i).held else C (.inl i)

def give (i : I) := if active s S i then (s i).moved else ∅

theorem partition (i : I) : keep s S i ∪ give s S i = C (.inl i) ∧
    Disjoint (keep s S i) (give s S i) := by
  by_cases h : active s S i
  · simpa [keep,give,h] using And.intro (s i).cover (s i).apart
  simp [keep,give,h]

theorem keep_sub (i : I) : keep s S i ⊆ C (.inl i) :=
  Set.subset_union_left.trans (partition s S i).1.subset

theorem give_sub (i : I) : give s S i ⊆ C (.inl i) :=
  Set.subset_union_right.trans (partition s S i).1.subset

def base (j : J) := C (.inr j) ∪ {x | ∃ i, (s i).home = j ∧ x ∈ keep s S i}

def region (j : J) := base s S j ∪ {x | ∃ i, target s i = j ∧ x ∈ give s S i}

theorem base_sub (j : J) : C (.inr j) ⊆ base s S j := Set.subset_union_left

theorem region_sub (j : J) : C (.inr j) ⊆ region s S j :=
  (base_sub s S j).trans Set.subset_union_left

theorem conn_base (full : Full G C) (j : J) : Connected G (base s S j) := by
  apply glue (full.1 _) (full.2.2.1 _)
  rintro i rfl
  by_cases h : active s S i
  · simpa [keep,h] using (s i).stays
  simp only [keep,h,ite_false]
  exact touch.join (full.2.2.2 _ _ Sum.inr_ne_inl) (full.2.2.1 _) (full.2.2.1 _)

theorem outside_sub (ok : safe s S) {i : I} (hi : active s S i) :
    C (s i).away ⊆ base s S (target s i) := by
  have notHome (a) (ha : a ∈ S) : (s a).home ≠ park s (s i).away := ok a ha i hi.1
  unfold target
  cases eq : (s i).away with
  | inr j => exact base_sub s S j
  | inl a =>
    have off : ¬active s S a := by
      intro ha
      have ne := notHome a ha.1
      rw [eq] at ne
      exact ne rfl
    intro x hx
    exact .inr ⟨a,rfl,by simpa [keep,off] using hx⟩

theorem conn_region (full : Full G C) (ok : safe s S) (j : J) :
    Connected G (region s S j) := by
  apply glue ((full.1 _).mono (base_sub s S j)) (conn_base s S full j)
  rintro i rfl
  by_cases h : active s S i
  · simp only [give,h,ite_true]
    exact ((s i).meets.symm.mono (outside_sub s S ok h) Set.Subset.rfl).join
      (conn_base s S full _) (s i).travels
  simpa [give,h] using conn_base s S full (target s i)

theorem cover_region (cover : (⋃ i, C i) = Set.univ) :
    (⋃ j, region s S j) = Set.univ := by
  apply Set.eq_univ_of_forall
  intro x
  obtain ⟨a,h⟩ := Set.mem_iUnion.mp (cover.symm ▸ Set.mem_univ x : x ∈ ⋃ i, C i)
  apply Set.mem_iUnion.mpr
  rcases a with i|j
  · rw [← (partition s S i).1] at h
    rcases h with hx|hx
    · exact ⟨(s i).home,.inl (.inr ⟨i,rfl,hx⟩)⟩
    exact ⟨target s i,.inr ⟨i,rfl,hx⟩⟩
  exact ⟨j,region_sub s S j h⟩

theorem unique_region (full : Full G C) {j k : J} {x : V}
    (hx : x ∈ region s S j) (hy : x ∈ region s S k) : j = k := by
  have eq {a b} (h : x ∈ C a) (l : x ∈ C b) : a = b :=
    by_contra fun ne ↦ Set.disjoint_left.mp (full.2.1 ne) h l
  have left {i a} (h : x ∈ C (.inl i)) (l : x ∈ C (.inl a)) : i = a := Sum.inl.inj (eq h l)
  rcases hx with (h|⟨i,rfl,h⟩)|⟨i,rfl,h⟩ <;> rcases hy with (l|⟨a,rfl,l⟩)|⟨a,rfl,l⟩
  · exact Sum.inr.inj (eq h l)
  · exact (Sum.inr_ne_inl (eq h (keep_sub s S a l))).elim
  · exact (Sum.inr_ne_inl (eq h (give_sub s S a l))).elim
  · exact (Sum.inl_ne_inr (eq (keep_sub s S i h) l)).elim
  · rw [left (keep_sub s S i h) (keep_sub s S a l)]
  · have ia := left (keep_sub s S i h) (give_sub s S a l)
    subst a
    exact (Set.disjoint_left.mp (partition s S i).2 h l).elim
  · exact (Sum.inl_ne_inr (eq (give_sub s S i h) l)).elim
  · have ia := left (give_sub s S i h) (keep_sub s S a l)
    subst a
    exact (Set.disjoint_left.mp (partition s S i).2 l h).elim
  rw [left (give_sub s S i h) (give_sub s S a l)]

theorem full_region (full : Full G C) (ok : safe s S) : Full G (region s S) := by
  refine ⟨fun j ↦ (full.1 _).mono (region_sub s S j),?_,conn_region s S full ok,?_⟩
  · exact fun j k ne ↦ Set.disjoint_left.mpr fun _ h l ↦ ne (unique_region s S full h l)
  exact fun j k ne ↦ touch.mono (full.2.2.2 _ _ (Sum.inr_injective.ne ne))
    (region_sub s S j) (region_sub s S k)

end Merge

end Kp.Toggle

end GroupOptimization.GeneralDeltaIP.Paper.S3
