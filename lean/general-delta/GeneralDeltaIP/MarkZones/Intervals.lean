import GeneralDeltaIP.MarkZones.Order

/-! # Disjoint intervals for groups of three successive marks

The two endpoints witnessing membership in a band can come from any of
the three marks. Cutting the band off at m makes the sentinel band empty.
-/

namespace GroupOptimization.GeneralDeltaIP.Mark.Zoning

variable {n d m : ℕ} {f : Fin (n * 3) → Fin 3 → ℕ} {i k : Fin n} {a b c t : Fin 3}

def band (f : Fin (n * 3) → Fin 3 → ℕ) (m : ℕ) (a b : Fin 3) (i : Fin n) : Set ℕ :=
  {x | x < m ∧ ∃ j l, f (idx i j) a ≤ x ∧ x ≤ f (idx i l) b}

theorem interval : Interval m (band f m a b i) := by
  refine ⟨fun _ h ↦ h.1,?_⟩
  rintro x ⟨_,j,_,left,_⟩ y ⟨small,_,l,_,right⟩ z xz zy
  exact ⟨zy.trans_lt small,j,l,left.trans xz,zy.trans right⟩

theorem contains (h : Positions (n * 3) d m f) (lo : a ≤ c) (hi : c ≤ b)
    (line : c.val < d) (i : Fin n) (j : Fin 3) : f (idx i j) c ∈ band f m a b i :=
  ⟨h.onLine _ _ line,j,j,(h.sorted _).monotone lo,(h.sorted _).monotone hi⟩

theorem separated (h : Apart f b c) :
    Disjoint (band f m a b i) (band f m c t k) := by
  apply Set.disjoint_left.mpr
  rintro x ⟨_,_,j,_,right⟩ ⟨_,l,_,left,_⟩
  exact (h (idx i j) (idx k l)).not_ge (left.trans right)

theorem runs (h : Run f a b) (ne : i ≠ k) :
    Disjoint (band f m a b i) (band f m a b k) := by
  apply Set.disjoint_left.mpr
  rintro x ⟨_,j,l,xj,xl⟩ ⟨_,p,q,xp,xq⟩
  rcases lt_or_gt_of_ne ne with ik | ki
  · exact (h (idx_lt ik l p)).not_ge (xp.trans xl)
  exact (h (idx_lt ki q j)).not_ge (xj.trans xq)

theorem singles (h : Positions (n * 3) d m f) (same : Consistent f) (a : Fin 3)
    (ne : i ≠ k) : Disjoint (band f m a a i) (band f m a a k) := by
  have ordered {u v : Fin n} (uv : u < v) :
      Disjoint (band f m a a u) (band f m a a v) := by
    apply Set.disjoint_left.mpr
    rintro x ⟨small,j,l,xj,xl⟩ ⟨_,p,q,xp,xq⟩
    have act : a.val < d := by
      by_contra! no
      rw [h.hub _ a no] at xj
      omega
    have lower := lt_of_le_of_ne (xj.trans xq) (distinct h (idx_lt uv j q).ne act a)
    exact ((same _ _ _ _ (idx_lt uv j q) (idx_lt uv l p) a a).mp lower).not_ge (xp.trans xl)
  exact (lt_or_gt_of_ne ne).elim ordered fun ki ↦ (ordered ki).symm

theorem empty_interval : Interval m ∅ :=
  ⟨Set.empty_subset _,fun _ hx ↦ hx.elim⟩

/-- Append an empty third zone when at most two bands are needed. -/
theorem pairwise {U V : Fin n → Set ℕ}
    (left : ∀ ⦃i k⦄, i ≠ k → Disjoint (U i) (U k))
    (right : ∀ ⦃i k⦄, i ≠ k → Disjoint (V i) (V k))
    (apart : ∀ i k, Disjoint (U i) (V k))
    (i : Fin n) (j : Fin 3) (k : Fin n) (l : Fin 3) (ne : (i,j) ≠ (k,l)) :
    Disjoint (![U i,V i,∅] j) (![U k,V k,∅] l) := by
  fin_cases j <;> fin_cases l
  · exact left (fun eq ↦ ne (Prod.ext eq rfl))
  · exact apart i k
  · exact Set.disjoint_empty _
  · exact (apart k i).symm
  · exact right (fun eq ↦ ne (Prod.ext eq rfl))
  · exact Set.disjoint_empty _
  all_goals exact Set.empty_disjoint _

end GroupOptimization.GeneralDeltaIP.Mark.Zoning
