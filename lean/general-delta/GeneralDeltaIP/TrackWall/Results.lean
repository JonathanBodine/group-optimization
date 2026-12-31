import GeneralDeltaChallenges.TrackWall

/-! # Coordinates, elementary steps and horizontal segments of the wall -/

namespace GroupOptimization.GeneralDeltaIP.Tracks

open Wall Interior Grid Relations

theorem wallPoints : WallPoints := by
  intro r
  refine ⟨?_,?_,?_⟩
  · intro P
    exact ⟨P.property.1,Nat.le_of_lt_succ P.val.1.isLt,P.property.2⟩
  · rintro x y ⟨a,b,c,d,e,f⟩
    exact ⟨⟨(⟨x,by omega⟩,⟨y,by omega⟩),a,c,d,e,f⟩,rfl,rfl⟩
  exact fun _ _ a b ↦ Subtype.ext (Prod.ext (Fin.ext a) (Fin.ext b))

theorem wallSteps : WallSteps := by
  intro r P Q
  constructor
  · rintro ⟨⟨e,he⟩,rfl,rfl⟩
    cases e with
    | inl p => exact .inl ⟨rfl,rfl⟩
    | inr p => exact .inr ⟨rfl,rfl,he.2.2 rfl⟩
  have build (e : Edge (2*r)) (l : left e = P.val) (h : right e = Q.val)
      (parity : col P = col Q → (col P + row P) % 2 = 1) :
      ∃ e, lo r e = P ∧ hi r e = Q := by
    have valid : edge r e := by
      rw [edge,l,h]
      exact ⟨P.property,Q.property,fun eq ↦ parity (congrArg Fin.val eq)⟩
    exact ⟨⟨e,valid⟩,Subtype.ext l,Subtype.ext h⟩
  have point := (wallPoints r).1 Q
  rcases point with ⟨_,bx,_,by',_⟩
  rintro (⟨x,y⟩|⟨x,y,parity⟩)
  · let i : Fin (2*r) := ⟨col P,by omega⟩
    exact build (.inl (i,P.val.2)) rfl (Prod.ext (Fin.ext x) (Fin.ext y)) (by omega)
  let j : Fin (2*r) := ⟨row P,by omega⟩
  exact build (.inr (P.val.1,j)) rfl (Prod.ext (Fin.ext x) (Fin.ext y)) (fun _ ↦ parity)

private theorem forward {r : ℕ} (P Q : Site r) (S : Set (Site r)) (w : Bits (Site r))
    (same : row P = row Q) (le : col P ≤ col Q)
    (inside : ∀ T : Site r, row T = row P → col P ≤ col T → col T ≤ col Q → T ∈ S)
    (step : ∀ e, lo r e ∈ S → hi r e ∈ S → w (lo r e) = w (hi r e)) : w P = w Q := by
  have go (n : ℕ) (T : Site r) (level : row T = row P)
      (atCol : col T = col P + n) (bound : col T ≤ col Q) : w P = w T := by
    induction n generalizing T with
    | zero =>
      exact congrArg w ((wallPoints r).2.2 P T (by omega) level.symm)
    | succ n ih =>
      have point : Point r (col P + n) (row P) := by
        have first := (wallPoints r).1 P
        have last := (wallPoints r).1 T
        unfold Point at *
        split_ifs at * <;> omega
      obtain ⟨U,x,y⟩ := (wallPoints r).2.1 _ _ point
      have prev := ih U y x (by omega)
      obtain ⟨e,loU,hiT⟩ := (wallSteps r U T).mpr (.inl ⟨by omega,y.trans level.symm⟩)
      have next := step e (loU.symm ▸ inside U y (by omega) (by omega))
        (hiT.symm ▸ inside T level (by omega) bound)
      rw [loU,hiT] at next
      exact prev.trans next
  exact go (col Q - col P) Q same.symm (by omega) le_rfl

theorem wallLine : WallLine := by
  intro r P Q S w same inside step
  rcases le_total (col P) (col Q) with le|le
  · rw [min_eq_left le,max_eq_right le] at inside
    exact forward P Q S w same le inside step
  rw [min_eq_right le,max_eq_left le,same] at inside
  exact (forward Q P S w same.symm le inside step).symm

end GroupOptimization.GeneralDeltaIP.Tracks
