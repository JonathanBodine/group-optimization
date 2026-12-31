import GeneralDeltaChallenges.PortCutSquares
import GeneralDeltaIP.TrackWall.Results

/-! # Two nested squares avoiding the prescribed sites -/

namespace GroupOptimization.GeneralDeltaIP.PortCut

open Wall Tracks Perimeter

/-- Among consecutive bands of columns there is one missing all the sites. -/
private theorem emptyBand {r k : ℕ} (B : Set (Site r)) (few : B.ncard ≤ k) (a w : ℕ) :
    ∃ x, a ≤ x ∧ x+w ≤ a+(k+1)*w ∧ ∀ P ∈ B, ¬ (x ≤ col P ∧ col P < x+w) := by
  let start (i : Fin (k+1)) := a + i.val*w
  by_contra! miss
  have hit (i : Fin (k+1)) : ∃ P : B, start i ≤ col P.val ∧ col P.val < start i + w := by
    have end_le : start i + w ≤ a+(k+1)*w := by
      rw [show start i + w = a + (i.val+1)*w by simp [start,Nat.add_mul,add_assoc]]
      exact Nat.add_le_add_left (Nat.mul_le_mul_right w i.isLt) _
    obtain ⟨P,hp,left,right⟩ := miss (start i) (Nat.le_add_right _ _) end_le
    exact ⟨⟨P,hp⟩,left,right⟩
  choose p left right using hit
  have apart (i j : Fin (k+1)) (lt : i < j) : p i ≠ p j := by
    have next : start i + w ≤ start j := by
      have le := Nat.mul_le_mul_right w (show i.val+1 ≤ j.val from lt)
      rw [Nat.add_mul,one_mul] at le
      unfold start
      omega
    intro eq
    have l := left j
    have u := right i
    rw [eq] at u
    omega
  have inj : Function.Injective p := by
    intro i j eq
    exact le_antisymm (le_of_not_gt (fun h ↦ apart _ _ h eq.symm))
      (le_of_not_gt (fun h ↦ apart _ _ h eq))
  have bound := Nat.card_le_card_of_injective p inj
  rw [Nat.card_fin,Nat.card_coe_set_eq] at bound
  omega

private theorem chooseScale (r k m : ℕ) (large : scale k m ≤ r) :
    ∃ s, 1 ≤ s ∧ 32000 * ((k+1)*((m+1)*s)) ≤ r ∧ r ≤ scale k m * s := by
  let d := 32000*(k+1)*(m+1)
  have pos : 0 < d := by unfold d; positivity
  have twice : scale k m = 2*d := by unfold scale d; ring
  rw [twice] at large ⊢
  let s := r/d
  have ones : 1 ≤ s := (Nat.le_div_iff_mul_le pos).mpr
    ((Nat.mul_le_mul_right d (show 1 ≤ 2 by decide)).trans large)
  have lower : d*s ≤ r := Nat.mul_div_le _ _
  have upper := Nat.mod_lt r pos
  have split : r%d + d*s = r := Nat.mod_add_div _ _
  have ds : d ≤ d*s := by simpa using Nat.mul_le_mul_left d ones
  refine ⟨s,ones,?_,?_⟩
  · simpa only [d,mul_assoc] using lower
  rw [mul_assoc]
  omega

theorem twoSquares : TwoSquares := by
  intro r k m large B few
  obtain ⟨s,positive,budget,scaleBound⟩ := chooseScale r k m large
  let n := (m+1)*s
  change 32000 * ((k+1)*n) ≤ r at budget
  have hn : 1 ≤ n := Nat.mul_pos (Nat.succ_pos _) positive
  have length : n ≤ (k+1)*n := by simpa using Nat.mul_le_mul_right n (Nat.succ_pos k)
  obtain ⟨x,hx,ux,empty⟩ := emptyBand B few r (8*n)
  rw [show (k+1)*(8*n) = 8*((k+1)*n) by ring] at ux
  refine ⟨x+1,r/2,n,hn,?_,?_,?_,?_⟩
  · unfold room
    omega
  · intro P hp
    simp only [square,window,Set.mem_ofPred_eq,close] at hp ⊢
    omega
  · intro P hp Q hq near
    apply empty P hp
    simp only [square,Set.mem_ofPred_eq,far,within,close] at hq near
    omega
  intro C small
  obtain ⟨a,ha,ua,clear⟩ := emptyBand C small (x+1+n) s
  change a+s ≤ x+1+n+n at ua
  refine ⟨a,r/2+n,s,positive,scaleBound,?_,?_,?_⟩
  · unfold room
    omega
  · intro P hp
    simp only [square,Set.mem_ofPred_eq] at hp ⊢
    omega
  exact Set.disjoint_left.mpr fun P hp hc ↦ clear P hc ⟨hp.1,hp.2.1⟩

theorem corner : Corner := by
  intro r hr
  have point : Point r 2 1 := by unfold Point; omega
  obtain ⟨o,x,y⟩ := (wallPoints r).2.1 _ _ point
  refine ⟨o,x,y,?_⟩
  simp only [window,Set.mem_ofPred_eq,close]
  omega

end GroupOptimization.GeneralDeltaIP.PortCut
