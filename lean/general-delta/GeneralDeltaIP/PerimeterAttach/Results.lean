import GeneralDeltaChallenges.PerimeterSide
import GeneralDeltaIP.TrackWall.Results

/-! # Attaching a partial row of a side strip to a neighboring full row -/

namespace GroupOptimization.GeneralDeltaIP.Perimeter

open Wall Tracks Relations

variable {r A y : ℕ} {upper : Bool}

private theorem horizontal (low : 12 ≤ y) (high : y+12 ≤ 2*r) :
    CanAttach (lo r) (hi r) (depth ⟨false,upper⟩) (along ⟨false,upper⟩) A y
      (direction r ⟨false,upper⟩ y) := by
  intro w S q P l u alongP pl pu left right _ here there flat
  change col P = y at alongP
  have hp := (wallPoints r).1 P
  have point : Point r (nextRow y q) (row P) := by
    unfold Point at hp ⊢
    cases q <;> simp only [nextRow,Bool.false_eq_true,↓reduceIte] <;> split_ifs <;> omega
  obtain ⟨Q,qx,qy⟩ := (wallPoints r).2.1 _ _ point
  have old : P ∈ S := here ⟨pl,pu,alongP.ge,alongP.le⟩
  have same : depth ⟨false,upper⟩ Q = depth ⟨false,upper⟩ P := by simp [depth,qy]
  have mem : Q ∈ box (depth ⟨false,upper⟩) (along ⟨false,upper⟩) 1 A
      (nextRow y q) (nextRow y q) :=
    ⟨(left.trans pl).trans_eq same.symm,same.trans_le (pu.trans right),qx.ge,qx.le⟩
  refine ⟨Q,mem,?_⟩
  have new := there mem
  cases q
  · change col Q = y-1 at qx
    obtain ⟨e,rfl,rfl⟩ := (wallSteps r Q P).mpr (.inl ⟨by omega,qy⟩)
    exact (flat e new old).symm
  change col Q = y+1 at qx
  obtain ⟨e,rfl,rfl⟩ := (wallSteps r P Q).mpr (.inl ⟨by omega,qy.symm⟩)
  exact flat e old new

/-- Depth one has the prescribed direction. The final two depths provide
both directions since adjacent columns have opposite parity. -/
private theorem choose_col {l u : ℕ} {q : Bool} (wide : 4 ≤ A) (room : A+10 ≤ r)
    (order : l ≤ u) (side : (l = 1 ∧ direction r ⟨true,upper⟩ y = q) ∨
      (l+1 ≤ A ∧ u = A)) :
    ∃ x, 1 ≤ x ∧ x ≤ 2*r ∧ l ≤ insideOf (2*r) upper x ∧ insideOf (2*r) upper x ≤ u ∧
      decide ((x+y)%2 = 1) = q := by
  rcases side with ⟨initial,dir⟩|⟨final,rfl⟩
  · refine ⟨if upper then 2*r else 1,?_,?_,?_,?_,dir⟩ <;>
      cases upper <;> simp [insideOf] <;> omega
  let a := insideOf (2*r) upper u
  let b := insideOf (2*r) upper (u-1)
  by_cases hit : decide ((a+y)%2 = 1) = q
  · refine ⟨a,?_,?_,?_,?_,hit⟩ <;> cases upper <;> simp [a,insideOf] <;> omega
  refine ⟨b,?_,?_,?_,?_,?_⟩
  all_goals cases upper <;> cases q <;> simp [a,b,insideOf] at hit ⊢ <;> omega

private theorem vertical (wide : 4 ≤ A) (room : A+10 ≤ r) (low : 12 ≤ y) (high : y+12 ≤ r) :
    CanAttach (lo r) (hi r) (depth ⟨true,upper⟩) (along ⟨true,upper⟩) A y
      (direction r ⟨true,upper⟩ y) := by
  intro w S q P l u alongP pl pu left right side here there flat
  change row P = y at alongP
  obtain ⟨x,bx,tx,lx,ux,dir⟩ := choose_col wide room (pl.trans pu) side
  have point (k : ℕ) (bot : 1 < k) (top : k < r) : Point r x k := by
    unfold Point
    omega
  obtain ⟨U,ux',uy⟩ := (wallPoints r).2.1 _ _ (point y (by omega) (by omega))
  obtain ⟨Q,qx,qy⟩ := (wallPoints r).2.1 _ _ (point (nextRow y q)
    (by cases q <;> simp [nextRow] <;> omega) (by cases q <;> simp [nextRow] <;> omega))
  have old : U ∈ S := by
    apply here
    simp only [box,Set.mem_ofPred_eq,depth,along,size,↓reduceIte,ux',uy]
    exact ⟨lx,ux,le_rfl,le_rfl⟩
  have mem : Q ∈ box (depth ⟨true,upper⟩) (along ⟨true,upper⟩) 1 A
      (nextRow y q) (nextRow y q) := by
    simp only [box,Set.mem_ofPred_eq,depth,along,size,↓reduceIte,qx,qy]
    exact ⟨left.trans lx,ux.trans right,le_rfl,le_rfl⟩
  refine ⟨Q,mem,Eq.trans ?_ (show w U = w Q from ?_)⟩
  · refine wallLine r P U S w (alongP.trans uy.symm) ?_ flat
    intro T level loT hiT
    apply here
    simp only [box,Set.mem_ofPred_eq,depth,along,size,↓reduceIte] at pl pu ⊢
    cases upper <;> simp [insideOf] at pl pu lx ux ⊢ <;> omega
  have new := there mem
  cases q
  · change row Q = y-1 at qy
    simp at dir
    obtain ⟨e,rfl,rfl⟩ := (wallSteps r Q U).mpr (.inr ⟨by omega,by omega,by omega⟩)
    exact (flat e new old).symm
  change row Q = y+1 at qy
  simp at dir
  obtain ⟨e,rfl,rfl⟩ := (wallSteps r U Q).mpr (.inr ⟨by omega,by omega,by omega⟩)
  exact flat e old new

theorem sideAttach : SideAttach := by
  rintro r A ⟨verticalSide,upper⟩ wide room y low high
  cases verticalSide
  · exact horizontal low high
  exact vertical wide room low high

end GroupOptimization.GeneralDeltaIP.Perimeter
