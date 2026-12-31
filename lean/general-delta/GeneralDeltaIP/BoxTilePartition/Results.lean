import GeneralDeltaChallenges.BoxTiles

/-! # Consecutive tiles strictly inside an outer square -/

namespace GroupOptimization.GeneralDeltaIP.BoxGrid

open Grid Interior

variable {n d m : ℕ}

private theorem ordered {i j : Fin (m+1)} (r d : ℕ) (lt : i < j) :
    tileStart r d i + d < tileStart r d j := by
  have h := Nat.mul_le_mul_right (d+1) (show i.val+1 ≤ j.val from lt)
  rw [Nat.succ_mul] at h
  unfold tileStart
  omega

private theorem unique {i j : Fin (m+1)} {r t : ℕ}
    (a : tileStart r d i ≤ t) (b : t ≤ tileStart r d i + d)
    (c : tileStart r d j ≤ t) (e : t ≤ tileStart r d j + d) : i = j := by
  rcases lt_trichotomy i j with lt|eq|lt
  · exact (not_lt_of_ge (c.trans b) (ordered r d lt)).elim
  · exact eq
  exact (not_lt_of_ge (a.trans e) (ordered r d lt)).elim

private theorem inside {i : Fin (m+1)} {r t : ℕ}
    (a : tileStart r d i ≤ t) (b : t ≤ tileStart r d i + d) :
    r < t ∧ t < r + size d m := by
  have h := Nat.mul_le_mul_right (d+1) i.isLt
  rw [Nat.succ_mul] at h
  unfold tileStart at a b
  unfold size
  omega

private theorem touch (r d : ℕ) (i : Fin m) :
    tileStart r d i.castSucc + d + 1 = tileStart r d i.succ := by
  simp only [tileStart,Fin.val_castSucc,Fin.val_succ,Nat.succ_mul]
  omega

private def corner (B : Box n d) (i j : ℕ) (hi : i ≤ d) (hj : j ≤ d) : Vertex n :=
  (⟨B.row + i,by have := B.fitRow; omega⟩,⟨B.col + j,by have := B.fitCol; omega⟩)

private theorem closed_corner (B : Box n d) (i j : ℕ) (hi : i ≤ d) (hj : j ≤ d) :
    B.closed (corner B i j hi hj) := by
  simp [Box.closed,corner,hi,hj]

theorem tilePartition : TilePartition := by
  intro n d m B A
  refine ⟨?_,?_,?_,?_⟩
  · rintro i j v ⟨a,b,c,e⟩ ⟨a',b',c',e'⟩
    exact Prod.ext (unique a b a' b') (unique c e c' e')
  · exact fun i ↦ ⟨_,closed_corner (tile B i) 0 0 (Nat.zero_le _) (Nat.zero_le _)⟩
  · rintro i v ⟨a,b,c,e⟩
    exact ⟨(inside a b).1,(inside a b).2,inside c e⟩
  rintro (⟨i,j⟩|⟨i,j⟩)
  · refine ⟨_,closed_corner (tile B (i.castSucc,j)) d 0 le_rfl (Nat.zero_le _),
      _,closed_corner (tile B (i.succ,j)) 0 0 (Nat.zero_le _) (Nat.zero_le _),?_⟩
    exact .inr ⟨rfl,.inl (touch B.row d i)⟩
  refine ⟨_,closed_corner (tile B (i,j.castSucc)) 0 d (Nat.zero_le _) le_rfl,
    _,closed_corner (tile B (i,j.succ)) 0 0 (Nat.zero_le _) (Nat.zero_le _),?_⟩
  exact .inl ⟨rfl,.inl (touch B.col d j)⟩

end GroupOptimization.GeneralDeltaIP.BoxGrid
