import GeneralDeltaChallenges.CylinderShell

/-! # Every edge of the square grid occurs between two shells -/

namespace GroupOptimization.GeneralDeltaIP.Cylinder

open Grid Interior

variable {m : ℕ}

private theorem turn {u v : Vertex (m+1)} (link : meeting u v) : meeting v u := by
  obtain ⟨x,hx,y,hy,e,he,j⟩ := link
  exact ⟨y,hy,x,hx,e,he,j.symm⟩

private theorem atFace (belongs : Belongs) (d : Layer m) (a : Fin 4) (t : Layer m)
    (lo : d ≤ t) (hi : t ≤ d.rev) : place d a t ∈ shell (face d a t) := by
  have h := belongs (lo.trans hi) a t
  rwa [clip,min_eq_right hi,max_eq_right lo] at h

private theorem acrossRing (around : Around) (belongs : Belongs)
    (d : Layer m) (a : Fin 4) (t : Fin (m+1)) (lo : d ≤ t.castSucc) (hi : t.succ ≤ d.rev) :
    meeting (face d a t.castSucc) (face d a t.succ) := by
  have le : t.castSucc ≤ t.succ := Fin.castSucc_lt_succ.le
  exact ⟨_,atFace belongs _ _ _ lo (le.trans hi),
    _,atFace belongs _ _ _ (lo.trans le) hi,around d a t⟩

private theorem acrossDepth (inward : Inward) (belongs : Belongs)
    (d : Fin (m+1)) (a : Fin 4) (t : Layer m) (lo : d.succ ≤ t) (hi : t ≤ d.succ.rev) :
    meeting (face d.castSucc a t) (face d.succ a t) := by
  have le : d.castSucc ≤ d.succ := Fin.castSucc_lt_succ.le
  exact ⟨_,atFace belongs _ _ _ (le.trans lo) (hi.trans (Fin.rev_le_rev.mpr le)),
    _,atFace belongs _ _ _ lo hi,inward d a t⟩

private theorem axes (around : Around) (inward : Inward) (belongs : Belongs)
    (x : Fin (m+1)) (y : Layer m) :
    meeting (x.castSucc,y) (x.succ,y) ∧ meeting (y,x.castSucc) (y,x.succ) := by
  have l : x.rev.castSucc.rev = x.succ := by
    apply Fin.ext
    simp only [Fin.val_rev, Fin.val_castSucc, Fin.val_succ]
    omega
  have r : x.rev.succ.rev = x.castSucc := by
    apply Fin.ext
    simp only [Fin.val_rev, Fin.val_castSucc, Fin.val_succ]
    omega
  -- Near either end of the varying coordinate the edge changes depth.
  by_cases near : x.castSucc < y ∧ x.castSucc < y.rev
  · have lo : x.succ ≤ y := near.1
    have hi : y ≤ x.succ.rev := by
      rw [← Fin.rev_le_rev, Fin.rev_rev]
      exact near.2
    have first := acrossDepth inward belongs x 3 y.rev near.2 (Fin.rev_le_rev.mpr lo)
    have second := acrossDepth inward belongs x 0 y lo hi
    simpa [face] using And.intro first second
  by_cases far : y < x.succ ∧ y.rev < x.succ
  · have lo : x.rev.succ ≤ y := by
      rw [← Fin.rev_le_rev, r]
      exact Nat.le_of_lt_succ far.2
    have hi : y ≤ x.rev.succ.rev := by rw [r]; exact Nat.le_of_lt_succ far.1
    have first := turn (acrossDepth inward belongs x.rev 1 y lo hi)
    have second := turn (acrossDepth inward belongs x.rev 2 y.rev
      (by rw [← Fin.rev_le_rev, r, Fin.rev_rev]; exact Nat.le_of_lt_succ far.1)
      (Fin.rev_le_rev.mpr lo))
    simpa [face,l,r] using And.intro first second
  -- Otherwise the edge runs along the ring set by the fixed coordinate.
  have bounds : (y ≤ x.castSucc ∧ x.succ ≤ y.rev) ∨ (y.rev ≤ x.castSucc ∧ x.succ ≤ y) := by
    simp only [Fin.lt_def,Fin.le_def,Fin.val_succ,Fin.val_castSucc] at near far ⊢
    omega
  rcases bounds with ⟨lo,hi⟩ | ⟨lo,hi⟩
  · have first := acrossRing around belongs y 0 x lo hi
    have second := turn (acrossRing around belongs y 3 x.rev
      (by rw [← Fin.rev_le_rev,l]; exact hi) (by rw [← Fin.rev_le_rev,r,Fin.rev_rev]; exact lo))
    simpa [face,l,r] using And.intro first second
  · have first := turn (acrossRing around belongs y.rev 2 x.rev
      (by rw [← Fin.rev_le_rev,l,Fin.rev_rev]; exact hi)
      (by rw [← Fin.rev_le_rev,r,Fin.rev_rev]; exact lo))
    have second := acrossRing around belongs y.rev 1 x lo (by rwa [Fin.rev_rev])
    simpa [face,l,r] using And.intro first second

theorem gridLinksOf (around : Around) (inward : Inward) (belongs : Belongs) : GridLinks := by
  intro m e
  rcases e with ⟨x,y⟩ | ⟨y,x⟩
  · exact (axes around inward belongs x y).1
  · exact (axes around inward belongs x y).2

end GroupOptimization.GeneralDeltaIP.Cylinder
