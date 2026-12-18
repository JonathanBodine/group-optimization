import GroupOptimization.Balls.Cover

/-!
# Short pieces and stopping intervals

Greedy failures split a walk into short pieces and individual exceptional
arcs. The former have real routes in D. Our occurrence types may also
represent artificial arcs outside D.
-/

namespace GroupOptimization.Balls

open GainGraphs WallAccess
open scoped Classical

variable {V E A G U : Type*}
  {D : GainMultidigraph V E G} {d : E → ℚ} {W : GainMultidigraph V A U} {w : A → ℚ}
  {u x y v : V} {xs ys : List A}

theorem Fitted.left (h : Fitted D d W w (xs ++ ys)) : Fitted D d W w xs :=
  fun a ha ↦ h a (List.mem_append_left ys ha)

theorem Fitted.right (h : Fitted D d W w (xs ++ ys)) : Fitted D d W w ys :=
  fun a ha ↦ h a (List.mem_append_right xs ha)

theorem Fitted.nonneg (h : Fitted D d W w xs) : 0 ≤ (xs.map w).sum := by
  induction xs with
  | nil => exact le_rfl
  | cons a l ih =>
    rw [List.map_cons,List.sum_cons]
    exact add_nonneg (h a List.mem_cons_self).1 (ih fun b hb ↦ h b (List.mem_cons_of_mem a hb))

theorem Fitted.mono (h : Fitted D d W w (xs ++ ys)) :
    (xs.map w).sum ≤ ((xs ++ ys).map w).sum ∧ (ys.map w).sum ≤ ((xs ++ ys).map w).sum := by
  rw [List.map_append,List.sum_append]
  exact ⟨le_add_of_nonneg_right h.right.nonneg,le_add_of_nonneg_left h.left.nonneg⟩

structure Piece (D : GainMultidigraph V E G) (d : E → ℚ) (W : GainMultidigraph V A U)
    (w : A → ℚ) (x : V) (xs : List A) (y : V) : Prop where
  fit : Fitted D d W w xs
  follows : Follows W x xs y
  cheap : (xs.map w).sum ≤ δ

theorem Piece.split (h : Piece D d W w u (xs ++ ys) v) :
    ∃ x, Piece D d W w u xs x ∧ Piece D d W w x ys v := by
  obtain ⟨x,hx,hy⟩ := (follows_append ..).mp h.follows
  exact ⟨x, ⟨h.fit.left,hx,h.fit.mono.1.trans h.cheap⟩,
    ⟨h.fit.right,hy,h.fit.mono.2.trans h.cheap⟩⟩

variable [AddCommGroup G]

theorem Piece.singleton {a : A} (h : Piece D d W w x [a] y) :
    W.tail a = x ∧ W.head a = y ∧ w a ≤ δ ∧ Reach D d x y (w a) := by
  obtain ⟨hs,ht⟩ := h.follows
  change W.head a = y at ht
  have hw : w a ≤ δ := by simpa using h.cheap
  obtain ⟨e,he,hf,hc⟩ := (h.fit a List.mem_cons_self).2 hw
  exact ⟨hs,ht,hw,by rw [← hs,← ht,← he,← hf]; exact (Reach.edge e).mono hc⟩

theorem Piece.route (h : Piece D d W w x xs y) : Reach D d x y (xs.map w).sum := by
  induction xs generalizing x with
  | nil =>
    have he : x = y := h.follows
    subst y
    exact Reach.nil _
  | cons a l ih =>
    obtain ⟨z,ha,hl⟩ := Piece.split (xs := [a]) (ys := l) h
    exact ha.singleton.2.2.2.add (ih hl)

theorem Piece.near (h : Piece D d W w x xs y) : Reach D d x y δ := h.route.mono h.cheap

/-- Both ends lie in both closed balls at the minimum radii. -/
def Inside (D : GainMultidigraph V E G) (d : E → ℚ) (p : V × V) (x : V) :=
  Reach D d p.1 x δ ∧ Reach D d x p.2 δ

theorem Piece.inside (h : Piece D d W w x xs y) (a : A) (ha : a ∈ xs) :
    w a ≤ δ ∧ Inside D d (x,y) (W.tail a) ∧ Inside D d (x,y) (W.head a) := by
  obtain ⟨s,t,rfl⟩ := List.append_of_mem ha
  obtain ⟨i,hs,hi⟩ := h.split
  obtain ⟨j,hj,ht⟩ := Piece.split (xs := [a]) (ys := t) hi
  obtain ⟨h₁,h₂,h₃,_⟩ := hj.singleton
  rw [show s ++ a :: t = (s ++ [a]) ++ t by simp] at h
  obtain ⟨j',hl,_⟩ := h.split
  obtain ⟨_,_,hl'⟩ := hl.split
  have h₄ := hl'.singleton.2.1
  rw [h₂] at h₄
  subst j'
  rw [h₁,h₂]
  exact ⟨h₃, ⟨hs.near,hi.near⟩, ⟨hl.near,ht.near⟩⟩

theorem stop {ok : V → Prop} (hf : Follows W u xs v) (hu : ok u) (hv : ¬ ok v) :
    ∃ l a r, xs = l ++ a :: r ∧ Follows W u l (W.tail a) ∧ Follows W (W.head a) r v ∧
      ok (W.tail a) ∧ ¬ ok (W.head a) := by
  induction xs generalizing u with
  | nil => exact (hv ((show u = v from hf) ▸ hu)).elim
  | cons a l ih =>
    obtain ⟨hs,ht⟩ := hf
    by_cases h : ok (W.head a)
    · obtain ⟨s,b,t,rfl,hb,hc,he,hf⟩ := ih ht h
      exact ⟨a :: s,b,t,rfl,⟨hs,hb⟩,hc,he,hf⟩
    · exact ⟨[],a,l,rfl,hs.symm,ht,hs.symm ▸ hu,h⟩

end GroupOptimization.Balls
