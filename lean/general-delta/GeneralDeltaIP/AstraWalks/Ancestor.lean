import GeneralDeltaIP.AstraWalks.Cadence

/-! # Projecting a return to the shortest repeated part of its list -/

noncomputable section
namespace GroupOptimization.GeneralDeltaIP.AstraWalks.Trails
open GeneralDeltaIP.Flow Finset
open scoped Classical

variable {V I U E : Type} {f : I → Dart V} {g : E → Dart U} {a b q : ℕ}

namespace Tour

variable {S : Finset I} {T : Tour f S} {C : Series} {m i j k : ℕ} {R : ℕ → Bool}
  {L : Tracks} {X Y : Finset ℕ}


variable {M : Tracks} {J : Type} {t : J → Thread}

def old (L : Tracks) (X : Finset ℕ) :=
  if h : ∃ Y ∈ L, X ⊆ Y then h.choose else ∅

theorem ancestor (h : Refines M L) (x : X ∈ M) : old L X ∈ L ∧ X ⊆ old L X := by
  unfold old
  rw [dite_eq_left (h _ x)]
  exact (h _ x).choose_spec

private theorem shortest (A : Series) (c : ClosedList M C m) (eq : A m = A 0)
    (inc : ∀ i ≤ m, A i ∈ L)
    (ne : ∀ i < m, A i ≠ A (i+1)) :
    ∃ s d, s+d ≤ m ∧ ClosedList L (fun i ↦ A (s+i)) d := by
  let P := ((range (m+1)) ×ˢ (range (m+1))).filter (fun z : ℕ × ℕ ↦
    z.1 < z.2 ∧ A z.1 = A z.2)
  have pos : 0 < m := lt_of_lt_of_le (by decide) c.1
  have mem (i j) (t : i < j) (u : j ≤ m) (e : A i = A j) : (i,j) ∈ P :=
    mem_filter.mpr ⟨mem_product.mpr ⟨mem_range.mpr (by omega),mem_range.mpr (by omega)⟩,t,e⟩
  obtain ⟨⟨s,z⟩,u,v⟩ := P.exists_min_image (fun p ↦ p.2-p.1) ⟨_,mem _ _ pos le_rfl eq.symm⟩
  obtain ⟨pair,t,e⟩ := mem_filter.mp u
  have endp := mem_range.mp (mem_product.mp pair).2
  change z < m+1 at endp
  change s < z at t
  change A s = A z at e
  have large : 2 ≤ z-s := by
    by_contra! small
    exact ne s (by omega) (by rw [show s+1 = z from by omega,e])
  have same {i j} (hi : i < z-s) (hj : j < z-s) (u : A (s+i) = A (s+j)) : ¬ i < j := by
    intro lt
    have bad := v _ (mem (s+i) (s+j) (by omega) (by omega) u)
    change z-s ≤ (s+j)-(s+i) at bad
    omega
  refine ⟨s,z-s,by omega,large,⟨fun i hi ↦ inc _ (by omega),?_⟩,?_⟩
  · intro i hi j hj h
    exact le_antisymm (le_of_not_gt (same hj hi h.symm)) (le_of_not_gt (same hi hj h))
  dsimp only
  rw [Nat.add_sub_of_le t.le,Nat.add_zero,e]

private theorem separation (a : X.Nonempty) (b : Before X Y) :
    ∃ z, (∀ i ∈ X, i < z) ∧ ∀ j ∈ Y, z ≤ j :=
  ⟨X.max' a + 1,fun _ h ↦ Nat.lt_succ_of_le (le_max' _ _ h),fun _ h ↦ b _ (max'_mem _ _) _ h⟩

theorem project (o : T.Orderly L) (l : Layout S.card M) (r : Refines M L)
    (c : ClosedList M C m) (p : T.Returns C m t) [Nonempty J] :
    (ClosedList L (old L ∘ C) m ∧ T.Returns (old L ∘ C) m t) ∨
    ∃ (B : Series) (d : ℕ) (z : J → Thread), d < m ∧ ClosedList L B d ∧ T.Returns B d z := by
  let A := old L ∘ C
  have ok (i) (u : i ≤ m) : A i ∈ L ∧ C i ⊆ A i := ancestor r (c.mem u)
  have eq : A m = A 0 := congrArg (old L) c.2.2
  have sep (i) (u : i < m) : A i ≠ A (i+1) := by
    have diff : C i ≠ C (i+1) := by
      by_cases last : i+1 = m
      · have pos := c.1
        rw [last,c.2.2]
        exact fun h ↦ (show i ≠ 0 from by omega) (c.2.1.2 u (show 0 < m from by omega) h)
      exact fun h ↦ (Nat.ne_of_lt (Nat.lt_succ_self _))
        (c.2.1.2 u (show i+1 < m from by omega) h)
    have h := p.1.valid (Classical.arbitrary J)
    exact o.simple.separate l (c.mem u.le) (c.mem u) diff (ok i u.le).1 (ok _ u.le).2
      (ok _ u).2 (h.points _ (by omega)).2 (h.points _ (by omega)).1 (h.link i (by omega))
  obtain ⟨s,d,le,short⟩ := shortest A c eq (fun i h ↦ (ok i h).1) sep
  by_cases full : d = m
  · subst d
    have sz : s = 0 := by omega
    subst s
    left
    refine ⟨by simpa only [Nat.zero_add] using short,⟨⟨?_,p.1.sep⟩,p.2⟩⟩
    intro j
    exact {(p.1.valid j) with points := fun i hi ↦
      ⟨(ok i (Nat.le_of_lt_succ hi)).2 ((p.1.valid j).points _ hi).1,
       (ok i (Nat.le_of_lt_succ hi)).2 ((p.1.valid j).points _ hi).2⟩}
  right
  have lt : d < m := by omega
  have pos := short.1
  refine ⟨_,d,_,lt,short,p.1.trim s (d+1) (by omega) (by omega) _
    (fun k h ↦ (ok _ (by omega)).2),?_⟩
  have distinct : C s ≠ C (s+d) := by
    by_cases last : s+d = m
    · rw [last,c.2.2]
      exact fun h ↦ (show s ≠ 0 from by omega)
        (c.2.1.2 (show s < m from by omega) (show 0 < m from by omega) h)
    exact fun h ↦ (show s ≠ s+d from by omega)
      (c.2.1.2 (show s < m from by omega) (show s+d < m from by omega) h)
  have x := c.mem (show s ≤ m from by omega)
  have y := c.mem le
  have bounds (j) : ((t j).trim s (d+1)).leave 0 ∈ C s ∧ ((t j).trim s (d+1)).arrive d ∈ C (s+d) := by
    simp only [Thread.trim,ite_true,ite_eq_right (show d ≠ 0 from by omega)]
    exact ⟨((p.1.valid j).points _ (by omega)).2,((p.1.valid j).points _ (by omega)).1⟩
  rcases l.order x y distinct with h|h
  · obtain ⟨z,u,v⟩ := separation (l.ok _ x).1 h
    exact ⟨z,.inl (fun j ↦ ⟨u _ (bounds j).1,v _ (bounds j).2⟩)⟩
  obtain ⟨z,u,v⟩ := separation (l.ok _ y).1 h
  exact ⟨z,.inr (fun j ↦ ⟨u _ (bounds j).2,v _ (bounds j).1⟩)⟩

end Tour
end GroupOptimization.GeneralDeltaIP.AstraWalks.Trails
