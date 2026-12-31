import GeneralDeltaChallenges.DetourWall
import GeneralDeltaIP.PerimeterBox.Results

/-! # Bypassing a single missing wall link -/

namespace GroupOptimization.GeneralDeltaIP.Detour

open Wall Tracks Relations

variable {r : ℕ} {l : Link r} {w : Bits (Site r)}

/-- Parity ensures that neither omitted corner lies on a vertical link. -/
private theorem verticalAt {x y : ℕ} (left : 1 ≤ x) (right : x ≤ 2*r)
    (low : 1 ≤ y) (high : y < r) (odd : (x+y)%2 = 1) :
    ∃ e : Link r, col (lo r e) = x ∧ col (hi r e) = x ∧
      row (lo r e) = y ∧ row (hi r e) = y+1 := by
  have a : Point r x y := by unfold Point; omega
  have b : Point r x (y+1) := by
    unfold Point
    split_ifs <;> omega
  obtain ⟨P,px,py⟩ := (wallPoints r).2.1 _ _ a
  obtain ⟨Q,qx,qy⟩ := (wallPoints r).2.1 _ _ b
  obtain ⟨e,rfl,rfl⟩ := (wallSteps r P Q).mpr (.inr ⟨px.trans qx.symm,by omega,by omega⟩)
  exact ⟨e,px,qx,py,qy⟩

/-- A horizontal segment works if the missing link does not lie on it. -/
private theorem segment (flat : ∀ e, e ≠ l → w (lo r e) = w (hi r e))
    (P Q : Site r) (level : row P = row Q)
    (avoid : row (lo r l) ≠ row P ∨ row (hi r l) ≠ row P ∨
      col (lo r l) < min (col P) (col Q) ∨ max (col P) (col Q) < col (hi r l)) :
    w P = w Q := by
  let S := {T : Site r | row T = row P ∧ min (col P) (col Q) ≤ col T ∧
    col T ≤ max (col P) (col Q)}
  refine wallLine r P Q S w level (fun _ h a b ↦ ⟨h,a,b⟩) ?_
  intro e he he'
  apply flat
  rintro rfl
  simp only [S,Set.mem_ofPred_eq] at he he'
  omega

private theorem bypassVertical (size : 10 ≤ r)
    (flat : ∀ e, e ≠ l → w (lo r e) = w (hi r e))
    (level : row (lo r l)+1 = row (hi r l)) : w (lo r l) = w (hi r l) := by
  have low := ((wallPoints r).1 (lo r l)).2.2.1
  have high := ((wallPoints r).1 (hi r l)).2.2.2.1
  obtain ⟨x,hx,ux,odd,ne⟩ : ∃ x, 1 ≤ x ∧ x ≤ 2*r ∧ (x+row (lo r l))%2 = 1 ∧
      x ≠ col (lo r l) := by
    by_cases h : row (lo r l)%2 = 0
    · by_cases c : col (lo r l) = 1
      · exact ⟨3,by omega,by omega,by omega,by omega⟩
      exact ⟨1,by omega,by omega,by omega,by omega⟩
    by_cases c : col (lo r l) = 2
    · exact ⟨4,by omega,by omega,by omega,by omega⟩
    exact ⟨2,by omega,by omega,by omega,by omega⟩
  obtain ⟨e,ex,_,ey,ey'⟩ := verticalAt (r := r) hx ux low (by omega) odd
  have other : e ≠ l := by rintro rfl; omega
  exact (segment flat _ _ ey.symm (by omega)).trans
    ((flat e other).trans (segment flat _ _ (ey'.trans level) (by omega)))

/-- The extreme vertical links between consecutive rows cover all columns
except the first or the last. At a boundary row this is the omitted corner. -/
private theorem chooseRows {x y : ℕ} (size : 10 ≤ r) (p : Point r x y)
    (q : Point r (x+1) y) :
    ∃ t, 1 ≤ t ∧ t < r ∧ (y = t ∨ y = t+1) ∧
      1+t%2 ≤ x ∧ x+1 ≤ 2*r-1+t%2 := by
  unfold Point at p q
  by_cases up : y < r ∧ 1+y%2 ≤ x ∧ x+1 ≤ 2*r-1+y%2
  · exact ⟨y,p.2.2.1,up.1,.inl rfl,up.2⟩
  refine ⟨y-1,?_⟩
  split_ifs at p q <;> omega

private theorem bypassHorizontal (size : 10 ≤ r)
    (flat : ∀ e, e ≠ l → w (lo r e) = w (hi r e))
    (next : col (lo r l)+1 = col (hi r l)) (level : row (lo r l) = row (hi r l)) :
    w (lo r l) = w (hi r l) := by
  have right := (wallPoints r).1 (hi r l)
  rw [← next,← level] at right
  obtain ⟨t,ht,ut,rows,leftCol,rightCol⟩ :=
    chooseRows size ((wallPoints r).1 (lo r l)) right
  obtain ⟨a,ax,ax',ay,ay'⟩ := verticalAt (r := r) (x := 1+t%2) (by omega) (by omega)
    ht ut (by omega)
  obtain ⟨b,bx,bx',by₁,by₂⟩ := verticalAt (r := r) (x := 2*r-1+t%2) (by omega) (by omega)
    ht ut (by omega)
  have edgeA := flat a (by rintro rfl; omega)
  have edgeB := flat b (by rintro rfl; omega)
  rcases rows with up | down
  · calc
      w (lo r l) = w (lo r a) := segment flat _ _ (by omega) (by omega)
      _ = w (hi r a) := edgeA
      _ = w (hi r b) := segment flat _ _ (by omega) (by omega)
      _ = w (lo r b) := edgeB.symm
      _ = w (hi r l) := segment flat _ _ (by omega) (by omega)
  calc
    w (lo r l) = w (hi r a) := segment flat _ _ (by omega) (by omega)
    _ = w (lo r a) := edgeA.symm
    _ = w (lo r b) := segment flat _ _ (by omega) (by omega)
    _ = w (hi r b) := edgeB
    _ = w (hi r l) := segment flat _ _ (by omega) (by omega)

theorem wallBypass : WallBypass := by
  intro r l size w step P _ Q _
  have flat (e : Link r) (ne : e ≠ l) : w (lo r e) = w (hi r e) :=
    step ⟨e,ne⟩ (Set.mem_univ _) (Set.mem_univ _)
  have all (e : Link r) : w (lo r e) = w (hi r e) := by
    by_cases eq : e = l
    · subst e
      rcases (wallSteps r (lo r l) (hi r l)).mp ⟨l,rfl,rfl⟩ with ⟨x,y⟩ | ⟨_,y,_⟩
      · exact bypassHorizontal size flat x y
      exact bypassVertical size flat y
    exact flat e eq
  obtain ⟨a,b,c,d,_⟩ := (wallPoints r).1 P
  obtain ⟨a',b',c',d',_⟩ := (wallPoints r).1 Q
  exact Perimeter.rectTied r 1 (2*r) 1 r le_rfl (by omega) le_rfl le_rfl (by omega) le_rfl
    w (fun e _ _ ↦ all e) P ⟨a,b,c,d⟩ Q ⟨a',b',c',d'⟩

end GroupOptimization.GeneralDeltaIP.Detour
