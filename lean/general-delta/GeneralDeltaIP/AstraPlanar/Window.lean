import GeneralDeltaIP.AstraPlanar.Coordinates

/-! # The two boundary strips of the split grid -/

set_option autoImplicit false
noncomputable section
namespace GroupOptimization.GeneralDeltaIP.Astra.Planar

open FlowScalar ResiduePatterns FlowPrivate Paper.S6.Tables Paper.S6.Planar GroupSFM GroupSFM.Machine
open GroupConstrainedIP
open scoped Classical
namespace Network
open Set
variable {a b c z : Point} {U T : Set Point}
namespace GridFlow
variable {p m : ℕ} {e f : Arc p m} {u v : Node} {L : Layout}

def limit (p m : ℕ) : ℝ := 6*((p:ℝ)+m)+10

theorem pos (p m) : 1 < limit p m := by unfold limit; linarith [Nat.cast_nonneg (α:=ℝ) p,Nat.cast_nonneg (α:=ℝ) m]

theorem peg (i) : (loc p (.inl i)).2 = 1 := by
  simp only [loc,face,pt,raw]
  split_ifs <;> simp only [Int.cast_sub,Int.cast_mul,Int.cast_neg,Int.cast_ofNat,
    Int.cast_one,Int.cast_natCast,Int.cast_add,min_def] <;> split_ifs <;>
    linarith [Nat.cast_nonneg (α:=ℝ) (p-1-i),Nat.cast_nonneg (α:=ℝ) (i-p)]

theorem loc_y (b r a) : 1 < (loc p (.inr (b,r,a))).2 := by
  cases b <;> simp only [loc,face,pt,raw,min_def] <;> split_ifs <;> push_cast <;> linarith [Nat.cast_nonneg (α:=ℝ) a,Nat.cast_nonneg (α:=ℝ) r]

theorem loc_ge (u) : 1 ≤ (loc p u).2 := by
  rcases u with i|⟨b,r,a⟩
  · exact (peg i).ge
  · exact (loc_y _ _ _).le

theorem peg_mono : StrictMono fun i ↦ (loc p (.inl i)).1 := by
  intro i j h
  simp only [loc,face,pt,raw]
  split_ifs <;> exact_mod_cast (by omega)

def window (p m : ℕ) (z : Point) :=
  (-limit p m < z.1 ∧ z.1 < limit p m) ∧ 0 < z.2 ∧ z.2 < limit p m

theorem raw_bound (h : Visible p m u) :
    (-(6*((p:ℤ)+m)+10) < (raw p u).1 + (raw p u).2 ∧
      (raw p u).1 + (raw p u).2 < 6*((p:ℤ)+m)+10) ∧
    4 + 2*(raw p u).1 - (raw p u).2 < 6*((p:ℤ)+m)+10 := by
  rcases u with i|⟨(_|_),r,a⟩ <;> simp only [Visible] at h <;>
    simp only [raw] <;> (try split_ifs) <;> omega

theorem loc_window (h : Visible p m u) : window p m (loc p u) := by
  have hy := loc_ge (p:=p) u
  have bound : 4 + 2*(pt (raw p u)).1 - (pt (raw p u)).2 < limit p m := by
    simp only [pt,limit]
    exact_mod_cast (raw_bound h).2
  unfold window
  refine ⟨?_,by linarith,?_⟩
  · simp only [loc,face,pt,limit]
    exact_mod_cast (raw_bound h).1
  · simp only [loc,face]
    linarith [min_le_left (2*(pt (raw p u)).1-(pt (raw p u)).2)
      ((pt (raw p u)).1-2*(pt (raw p u)).2)]

private theorem lower_blend (z w : Point) (a : 1 ≤ (face z).2) (b : 1 ≤ (face w).2)
    {t} (ht : t ∈ Ioo (0:ℝ) 1) : 1 ≤ (face (blend z w t)).2 := by
  simp only [face,blend,between] at a b ⊢
  have left := min_le_left (2*z.1-z.2) (z.1-2*z.2)
  have right := min_le_right (2*z.1-z.2) (z.1-2*z.2)
  have left' := min_le_left (2*w.1-w.2) (w.1-2*w.2)
  have right' := min_le_right (2*w.1-w.2) (w.1-2*w.2)
  rw [← sub_le_iff_le_add',le_min_iff]
  constructor
  · nlinarith [mul_nonneg (sub_nonneg.mpr ht.2.le) (show 0 ≤ 2*z.1-z.2+1 by linarith),
      mul_nonneg ht.1.le (show 0 ≤ 2*w.1-w.2+1 by linarith)]
  · nlinarith [mul_nonneg (sub_nonneg.mpr ht.2.le) (show 0 ≤ z.1-2*z.2+1 by linarith),
      mul_nonneg ht.1.le (show 0 ≤ w.1-2*w.2+1 by linarith)]

theorem segment_ge (h : z ∈ segment e) : 1 ≤ z.2 := by
  obtain ⟨_,⟨t,g,rfl⟩,rfl⟩ := h
  exact lower_blend _ _ (loc_ge _) (loc_ge _) g

theorem segment_window (h : z ∈ segment e) : window p m z := by
  have hy := segment_ge h
  obtain ⟨q,hq,rfl⟩ := h
  obtain ⟨a,b⟩ := (step e).bounds hq
  have ht := (loc_window (endpoints e).1).1.1
  have hh := (loc_window (endpoints e).2.1).1.2
  have bound : 4 + 2*(pt (raw p (tail e))).1 - (pt (raw p (tail e))).2 < limit p m := by
    simp only [pt,limit]
    exact_mod_cast (raw_bound (endpoints e).1).2
  unfold window
  simp only [interval] at a b
  simp only [loc,face,pt] at ht hh bound hy ⊢
  refine ⟨⟨by linarith [a.1,b.1],by linarith [a.2.2.2,b.2.2.2]⟩,by linarith,?_⟩
  linarith [a.2.1,b.1,min_le_left (2*q.1-q.2) (q.1-2*q.2)]

end GridFlow
end Network

end GroupOptimization.GeneralDeltaIP.Astra.Planar
