module

public import GroupOptimization.Minimization.Isolation

/-!
# Least minimizers by single-vertex exclusion

An ordinary solver may break ties arbitrarily. The least minimizer is reconstructed using
only its value and tests that exclude one more vertex. All tests may be performed in parallel.
This is the tie-handling step in Paper I, Lemma 2.2.
-/

@[expose] public section

namespace GroupOptimization.GroupSFM

open GroupOptimization.Positive

variable {V C : Type*} [DecidableEq V] {L : Finset (Finset V)}
variable {S X P Q : Finset V} {f : Finset V → C}

/-- The full output contract of one ordinary call. -/
def OptimalReply [LE C] (L : Finset (Finset V)) (f : Finset V → C) : Reply V C → Prop
  | none => L = ∅
  | some (S, z) => AttainsMinimum L f S ∧ z = f S

/-- A stronger contract, with the same encoding. -/
def LeastAnswer [LE C] (L : Finset (Finset V)) (f : Finset V → C) : Reply V C → Prop
  | none => L = ∅
  | some (S, z) => LeastOptimizer L f S ∧ z = f S

omit [DecidableEq V] in
theorem LeastAnswer.answer [LE C] {a : Reply V C} (ha : LeastAnswer L f a) :
    OptimalReply L f a := by
  rcases a with _ | ⟨S, z⟩
  · exact ha
  · exact ⟨ha.1.1, ha.2⟩

omit [DecidableEq V] in
theorem LeastAnswer.unique [LE C] {a : Reply V C} (ha : LeastAnswer L f a)
    (hs : LeastOptimizer L f S) : a = some (S, f S) := by
  rcases a with _ | ⟨X, z⟩
  · have hm := hs.1.1
    rw [show L = ∅ from ha] at hm
    exact (Finset.notMem_empty _ hm).elim
  · obtain ⟨hx, rfl⟩ := (show LeastOptimizer L f X ∧ z = f X from ha)
    have he := Finset.Subset.antisymm (hx.2 _ hs.1.1 (hs.1.2 _ hx.1.1))
      (hs.2 _ hx.1.1 (hx.1.2 _ hs.1.1))
    rw [he]

theorem mem_pin_insert {v : V} :
    S ∈ pin L P (insert v Q) ↔ S ∈ pin L P Q ∧ v ∉ S := by
  simp only [mem_pin, Finset.disjoint_left, Finset.mem_insert]
  grind

section

variable [AddCommGroup C] [LinearOrder C] [IsOrderedAddMonoid C]

/-- Any two minimizers have a minimizing intersection. -/
theorem AttainsMinimum.inter (hL : UnionInterClosed L) (hf : SubmodularOn L f)
    (hs : AttainsMinimum L f S) (hx : AttainsMinimum L f X) : AttainsMinimum L f (S ∩ X) := by
  have hle := hf hs.1 hx.1
  have hu := hx.2 _ (hL.union hs.1 hx.1)
  have h : f (S ∩ X) ≤ f S :=
    le_of_add_le_add_right ((add_le_add le_rfl hu).trans hle)
  exact ⟨hL.inter hs.1 hx.1, fun Y hy ↦ h.trans (hs.2 Y hy)⟩

theorem exists_least (hL : UnionInterClosed L) (hf : SubmodularOn L f) (hn : L.Nonempty) :
    ∃ S : Finset V, LeastOptimizer L f S := by
  obtain ⟨A, ha, hmin⟩ := L.exists_min_image f hn
  let M := L.filter fun Y ↦ f Y ≤ f A
  obtain ⟨S, hs, hc⟩ := M.exists_min_image Finset.card
    ⟨A, Finset.mem_filter.mpr ⟨ha, le_rfl⟩⟩
  obtain ⟨hs, hle⟩ := Finset.mem_filter.mp hs
  have hopt : AttainsMinimum L f S := ⟨hs, fun Y hy ↦ hle.trans (hmin Y hy)⟩
  refine ⟨S, hopt, fun X hx hxs ↦ ?_⟩
  have hi := hopt.inter hL hf ⟨hx, fun Y hy ↦ hxs.trans (hopt.2 Y hy)⟩
  have he := Finset.eq_of_subset_of_card_le Finset.inter_subset_left
    (hc _ (Finset.mem_filter.mpr ⟨hi.1, hi.2 _ ha⟩))
  exact he ▸ (show S ∩ X ⊆ X from Finset.inter_subset_right)

end

variable [LinearOrder C]

/-- An empty answer is treated as an infinite value. -/
def raised (c : C) : Reply V C → Bool
  | none => true
  | some (_, d) => decide (c < d)

/-- Discard all ordinary witnesses. Only the base value and the exclusion tests are needed. -/
def recover [Fintype V] (base : Reply V C) (test : V → Reply V C) : Reply V C :=
  base.map fun a ↦ (Finset.univ.filter (fun v ↦ raised a.2 (test v)), a.2)

/-- A vertex is in the least minimizer exactly when excluding it raises the optimum. -/
theorem raised_iff (hs : LeastOptimizer (pin L P Q) f S) {v : V} {a : Reply V C}
    (ha : OptimalReply (pin L P (insert v Q)) f a) : raised (f S) a ↔ v ∈ S := by
  rcases a with _ | ⟨X, z⟩
  · simp only [raised, true_iff]
    by_contra hn
    have hm := mem_pin_insert.mpr ⟨hs.1.1, hn⟩
    rw [show pin L P (insert v Q) = ∅ from ha] at hm
    exact Finset.notMem_empty _ hm
  · obtain ⟨hx, rfl⟩ := (show AttainsMinimum (pin L P (insert v Q)) f X ∧ z = f X from ha)
    obtain ⟨hx', hv⟩ := mem_pin_insert.mp hx.1
    simp only [raised, decide_eq_true_eq]
    constructor
    · intro h
      by_contra hn
      exact (not_le_of_gt h) (hx.2 _ (mem_pin_insert.mpr ⟨hs.1.1, hn⟩))
    · intro h
      exact lt_of_not_ge fun hle ↦ hv (hs.2 _ hx' hle h)

variable [Fintype V] [AddCommGroup C] [IsOrderedAddMonoid C]

/-- Paper I, Lemma 2.2, for a single pair of membership requirements. Includes an empty
family and the case of a ground set with no vertices. -/
theorem recover_correct (hL : UnionInterClosed L) (hf : SubmodularOn L f)
    {base : Reply V C} {test : V → Reply V C}
    (hb : OptimalReply (pin L P Q) f base)
    (ht : ∀ v, OptimalReply (pin L P (insert v Q)) f (test v)) :
    LeastAnswer (pin L P Q) f (recover base test) := by
  rcases base with _ | ⟨X, c⟩
  · exact hb
  · obtain ⟨hx, rfl⟩ := (show AttainsMinimum (pin L P Q) f X ∧ c = f X from hb)
    obtain ⟨S, hs⟩ := exists_least (pin_ring hL P Q) (hf.restrict P Q) ⟨X, hx.1⟩
    have eq := le_antisymm (hx.2 _ hs.1.1) (hs.1.2 _ hx.1)
    have he : Finset.univ.filter (fun v ↦ raised (f S) (test v)) = S := by
      ext v
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, raised_iff hs (ht v)]
    simp [recover, eq, he, LeastAnswer, hs]

end GroupOptimization.GroupSFM
