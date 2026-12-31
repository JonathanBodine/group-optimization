import GeneralDeltaChallenges.TrackAxes

/-! # Orienting a homogeneous family of disjoint conflict boxes -/

namespace GroupOptimization.GeneralDeltaIP.Track

open Function
open scoped Classical

variable {I P Q : Type} [LinearOrder P] [LinearOrder Q] {n : ℕ}

private theorem before {a b c d u v : P} (dis : Disjoint (Set.Icc a b) (Set.Icc c d))
    (order : a ≤ c) (hu : u ∈ Set.Icc a b) (hv : v ∈ Set.Icc c d) : u < v := by
  by_contra! h
  exact Set.disjoint_left.mp dis (show c ∈ Set.Icc a b from ⟨order,hv.1.trans (h.trans hu.2)⟩)
    ⟨le_rfl,hv.1.trans hv.2⟩

private theorem trend (lo hi : Fin n → P)
    (dis : ∀ i j, i < j → Disjoint (Set.Icc (lo i) (hi i)) (Set.Icc (lo j) (hi j)))
    (same : ∀ i j u v, i < j → u < v →
      decide (lo i < lo j) = decide (lo u < lo v)) :
    (∀ i j, i < j → ∀ a ∈ Set.Icc (lo i) (hi i), ∀ b ∈ Set.Icc (lo j) (hi j), a < b) ∨
    (∀ i j, i < j → ∀ a ∈ Set.Icc (lo i) (hi i), ∀ b ∈ Set.Icc (lo j) (hi j), b < a) := by
  by_cases h : ∀ i j, i < j → lo i < lo j
  · exact .inl fun i j ij _ ha _ hb ↦ before (dis i j ij) (h i j ij).le ha hb
  push Not at h
  obtain ⟨u,v,uv,h⟩ := h
  right
  intro i j ij a ha b hb
  have le : lo j ≤ lo i := by
    by_contra! lt
    have eq := same i j u v ij uv
    simp [lt,not_lt.mpr h] at eq
  exact before (dis i j ij).symm le hb ha

private theorem ordered_pairs (pairs : FindPair) (x : I → P) (y : I → Q)
    (f : Fin n → conflict x y)
    (up : ∀ i j, i < j → ∀ a ∈ box x y (f i).val, ∀ b ∈ box x y (f j).val, x a < x b)
    (order : (∀ i j, i < j → ∀ a ∈ box x y (f i).val, ∀ b ∈ box x y (f j).val, y a < y b) ∨
      (∀ i j, i < j → ∀ a ∈ box x y (f i).val, ∀ b ∈ box x y (f j).val, y b < y a)) :
    ∃ v : Fin n → Bool → I, reversal x y v ∨ reversal x (OrderDual.toDual ∘ y) v := by
  have pick (d : Bool) (i : Fin n) :
      ∃ p : Bool → I, (∀ a, p a ∈ box x y (f i).val) ∧ x (p false) < x (p true) ∧
        (if d then y (p true) < y (p false) else y (p false) < y (p true)) := by
    obtain ⟨a,ha,b,hb,hx,hy⟩ := pairs x y _ (f i).property d
    refine ⟨fun s ↦ if s then b else a, ?_, hx, hy⟩
    intro s
    cases s
    · exact ha
    · exact hb
  rcases order with inc | dec
  · choose v mem hx hy using pick true
    exact ⟨v,.inl ⟨fun i j ij a b ↦ up i j ij _ (mem i a) _ (mem j b),
      fun i j ij a b ↦ inc i j ij _ (mem i a) _ (mem j b),fun i ↦ ⟨hx i,hy i⟩⟩⟩
  choose v mem hx hy using pick false
  exact ⟨v,.inr ⟨fun i j ij a b ↦ up i j ij _ (mem i a) _ (mem j b),
    fun i j ij a b ↦ dec i j ij _ (mem i a) _ (mem j b),fun i ↦ ⟨hx i,hy i⟩⟩⟩

theorem orient_of_thin (thin : Thin) (pairs : FindPair) : Orient := by
  intro n
  obtain ⟨k,limit⟩ := thin n (Fintype.card (Bool × Bool))
  refine ⟨k,?_⟩
  intro I P Q _ _ x y D big dis
  let g := D.equivFin.symm
  let col (i j : Fin D.card) :=
    (decide ((g i).val.val.1.1 < (g j).val.val.1.1),
      decide ((g i).val.val.2.1 < (g j).val.val.2.1))
  obtain ⟨e,same⟩ := limit big le_rfl col
  let f : Fin n → conflict x y := fun i ↦ (g (e i)).val
  have sep (i j : Fin n) (ij : i < j) : Disjoint (region x y (f i)) (region x y (f j)) :=
    dis (g (e i)).property (g (e j)).property
      (fun eq ↦ ij.ne (e.injective (g.injective (Subtype.ext eq))))
  have horiz := trend (fun i ↦ (f i).val.1.1) (fun i ↦ (f i).val.1.2)
    (fun i j ij ↦ Set.disjoint_left.mpr fun u hu hv ↦ Set.disjoint_left.mp (sep i j ij)
      (.inl ⟨u,hu,rfl⟩) (.inl ⟨u,hv,rfl⟩))
    (fun i j u v ij uv ↦ congrArg Prod.fst (same i j u v ij uv))
  have vert := trend (fun i ↦ (f i).val.2.1) (fun i ↦ (f i).val.2.2)
    (fun i j ij ↦ Set.disjoint_left.mpr fun u hu hv ↦ Set.disjoint_left.mp (sep i j ij)
      (.inr ⟨u,hu,rfl⟩) (.inr ⟨u,hv,rfl⟩))
    (fun i j u v ij uv ↦ congrArg Prod.snd (same i j u v ij uv))
  rcases horiz with right | left
  · apply ordered_pairs pairs x y f (fun i j ij _ a _ b ↦ right i j ij _ a.1 _ b.1)
    exact vert.imp (fun h i j ij _ a _ b ↦ h i j ij _ a.2 _ b.2)
      (fun h i j ij _ a _ b ↦ h i j ij _ a.2 _ b.2)
  apply ordered_pairs pairs x y (fun i ↦ f i.rev)
    (fun i j ij _ a _ b ↦ left j.rev i.rev (Fin.rev_lt_rev.mpr ij) _ b.1 _ a.1)
  exact vert.symm.imp (fun h i j ij _ a _ b ↦ h j.rev i.rev (Fin.rev_lt_rev.mpr ij) _ b.2 _ a.2)
    (fun h i j ij _ a _ b ↦ h j.rev i.rev (Fin.rev_lt_rev.mpr ij) _ b.2 _ a.2)

end GroupOptimization.GeneralDeltaIP.Track
