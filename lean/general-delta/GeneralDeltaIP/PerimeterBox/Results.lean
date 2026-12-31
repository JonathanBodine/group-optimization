import GeneralDeltaChallenges.PerimeterSide
import GeneralDeltaIP.TrackWall.Results

/-! # Connectivity of rectangles in the four side coordinates -/

namespace GroupOptimization.GeneralDeltaIP.Perimeter

open Tracks Wall

theorem rectTied : RectTied := by
  intro r l u b c hl width hu hb hbc hc w step
  let S := box (col (r := r)) row l u b c
  have horizontal (P Q : Site r) (hp : P ∈ S) (hq : Q ∈ S) (same : row P = row Q) :
      w P = w Q := by
    apply wallLine r P Q S w same _ step
    intro T ht ht₁ ht₂
    simp only [S, box, Set.mem_ofPred_eq] at hp hq ⊢
    omega
  have point (x y : ℕ) (hx : l+1 ≤ x) (hx' : x ≤ l+2) (hy : b ≤ y) (hy' : y ≤ c) :
      ∃ P ∈ S, col P = x ∧ row P = y := by
    have valid : Point r x y := by
      unfold Point
      split_ifs <;> omega
    obtain ⟨P,px,py⟩ := (wallPoints r).2.1 x y valid
    exact ⟨P,⟨by omega, by omega, by omega, by omega⟩,px,py⟩
  obtain ⟨O,ho,_,baseRow⟩ := point (l+1) b le_rfl (by omega) le_rfl hbc
  have reach (y : ℕ) (hy : b ≤ y) (hy' : y ≤ c) :
      ∀ P ∈ S, row P = y → w O = w P := by
    induction y, hy using Nat.le_induction with
    | base =>
      intro P hp py
      exact horizontal O P ho hp (baseRow.trans py.symm)
    | succ y hy ih =>
      intro P hp py
      have parity : ∃ x, l+1 ≤ x ∧ x ≤ l+2 ∧ (x+y)%2 = 1 := by
        by_cases h : (l+1+y)%2 = 1
        · exact ⟨l+1,le_rfl,by omega,h⟩
        exact ⟨l+2,by omega,le_rfl,by omega⟩
      obtain ⟨x,hx,hx',odd⟩ := parity
      obtain ⟨L,hL,lx,ly⟩ := point x y hx hx' hy (by omega)
      obtain ⟨H,hH,hx,hy⟩ := point x (y+1) hx hx' (by omega) hy'
      obtain ⟨e,left,right⟩ := (wallSteps r L H).mpr
        (.inr ⟨lx.trans hx.symm,by omega,by omega⟩)
      have vertical := step e (left.symm ▸ hL) (right.symm ▸ hH)
      rw [left,right] at vertical
      exact (ih (by omega) L hL ly).trans
        (vertical.trans (horizontal H P hH hp (hy.trans py.symm)))
  intro P hp Q hq
  exact (reach _ hp.2.2.1 hp.2.2.2 P hp rfl).symm.trans
    (reach _ hq.2.2.1 hq.2.2.2 Q hq rfl)

theorem sideBox : SideBox := by
  intro r A e _ room l u b c hl width hu hb height hc
  rcases e with ⟨_ | _, _ | _⟩ <;> simp only [length, Bool.false_eq_true, ↓reduceIte] at hc
  · have eq : box (depth ⟨false,false⟩ (r := r)) (along ⟨false,false⟩) l u b c =
        box col row b c l u := by
      ext P
      simp only [box, Set.mem_ofPred_eq, depth, along, insideOf, Bool.false_eq_true, ↓reduceIte]
      omega
    rw [eq]
    exact rectTied r b c l u hb height hc hl (by omega) (by omega)
  · have eq : box (depth ⟨false,true⟩ (r := r)) (along ⟨false,true⟩) l u b c =
        box col row b c (r+1-u) (r+1-l) := by
      ext P
      simp only [box, Set.mem_ofPred_eq, depth, along, insideOf, size,
        Bool.false_eq_true, ↓reduceIte]
      omega
    rw [eq]
    exact rectTied r b c _ _ hb height hc (by omega) (by omega) (by omega)
  · exact rectTied r l u b c hl width (by omega) hb (by omega) hc
  · have eq : box (depth ⟨true,true⟩ (r := r)) (along ⟨true,true⟩) l u b c =
        box col row (2*r+1-u) (2*r+1-l) b c := by
      ext P
      simp only [box, Set.mem_ofPred_eq, depth, along, insideOf, size, ↓reduceIte]
      omega
    rw [eq]
    exact rectTied r _ _ b c (by omega) (by omega) (by omega) hb (by omega) hc

end GroupOptimization.GeneralDeltaIP.Perimeter
