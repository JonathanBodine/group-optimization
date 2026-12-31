import GeneralDeltaIP.PerimeterAttach.Results
import GeneralDeltaIP.PerimeterBox.Results

/-! # The canvas of a wall side -/

namespace GroupOptimization.GeneralDeltaIP.Perimeter

open Tracks Wall BoxGrid

variable {r A : ℕ}

/-- At depths at least two, the two omitted wall corners cause no exceptions. -/
private theorem realize (e : Side) (room : A+10 ≤ r) (x y : ℕ)
    (hx : 2 ≤ x) (ux : x ≤ A+4) (hy : 1 ≤ y) (uy : y ≤ length r e) :
    ∃ P : Site r, depth e P = x ∧ along e P = y ∧
      col P = (if e.vertical then insideOf (2*r) e.upper x else y) ∧
      row P = (if e.vertical then y else insideOf r e.upper x) := by
  have valid : Point r (if e.vertical then insideOf (2*r) e.upper x else y)
      (if e.vertical then y else insideOf r e.upper x) := by
    rcases e with ⟨_ | _, _ | _⟩ <;>
      simp [Point,insideOf,length] at uy ⊢ <;> split_ifs <;> omega
  obtain ⟨P,px,py⟩ := (wallPoints r).2.1 _ _ valid
  refine ⟨P, ?_, ?_, px, py⟩ <;>
    rcases e with ⟨_ | _, _ | _⟩ <;> simp [depth,along,size,insideOf,px,py] <;> omega

private theorem chooseParity (x y : ℕ) :
    ∃ t, x ≤ t ∧ t ≤ x+1 ∧ (t+y)%2 = 1 := by
  by_cases h : (x+y)%2 = 1
  · exact ⟨x,le_rfl,by omega,h⟩
  exact ⟨x+1,by omega,le_rfl,by omega⟩

private theorem neighbor (e : Side) (wide : 4 ≤ A) (room : A+10 ≤ r)
    (y : ℕ) (hy : 1 ≤ y) (uy : y < length r e) :
    Bridge (lo r) (hi r) (box (depth e) (along e) 1 A y y)
      (box (depth e) (along e) 1 A (y+1) (y+1)) := by
  have pick : ∃ x, 2 ≤ x ∧ x ≤ 3 ∧ (insideOf (2*r) e.upper x + y)%2 = 1 := by
    cases e.upper
    · exact chooseParity 2 y
    obtain ⟨t,ht,ut,h⟩ := chooseParity (2*r-2) y
    refine ⟨2*r+1-t,by omega,by omega,?_⟩
    simp [insideOf]
    omega
  obtain ⟨x,hx,ux,odd⟩ := pick
  obtain ⟨P,px,py,pc,pr⟩ := realize e room x y hx (by omega) hy uy.le
  obtain ⟨Q,qx,qy,qc,qr⟩ := realize e room x (y+1) hx (by omega) (by omega) uy
  have edge : ∃ j, lo r j = P ∧ hi r j = Q := by
    rw [wallSteps]
    split_ifs at pc pr qc qr <;> omega
  obtain ⟨j,rfl,rfl⟩ := edge
  exact ⟨j,.inl ⟨⟨by omega,by omega,py.ge,py.le⟩,⟨by omega,by omega,qy.ge,qy.le⟩⟩⟩

private theorem endRow (e : Side) (wide : 4 ≤ A) (room : A+10 ≤ r)
    (y : ℕ) (hy : 1 ≤ y) (uy : y < length r e) :
    Bridge (lo r) (hi r) (box (depth e) (along e) 1 A y (y+1))
      (box (depth e) (along e) (A+1) (A+4) 1 (length r e)) := by
  obtain ⟨t,ht,ut,odd⟩ := chooseParity y (if e.upper then r-A else A)
  obtain ⟨P,px,py,pc,pr⟩ := realize e room A t (by omega) (by omega) (by omega) (by omega)
  obtain ⟨Q,qx,qy,qc,qr⟩ := realize e room (A+1) t (by omega) (by omega) (by omega) (by omega)
  have first : P ∈ box (depth e) (along e) 1 A y (y+1) :=
    ⟨by omega,px.le,by omega,by omega⟩
  have last : Q ∈ box (depth e) (along e) (A+1) (A+4) 1 (length r e) :=
    ⟨qx.ge,by omega,by omega,by omega⟩
  have edge : (∃ j, lo r j = P ∧ hi r j = Q) ∨ (∃ j, lo r j = Q ∧ hi r j = P) := by
    rw [wallSteps,wallSteps]
    unfold insideOf at pc pr qc qr
    split_ifs at pc pr qc qr odd <;> omega
  rcases edge with ⟨j,rfl,rfl⟩ | ⟨j,rfl,rfl⟩
  · exact ⟨j,.inl ⟨first,last⟩⟩
  exact ⟨j,.inr ⟨last,first⟩⟩

theorem wallCanvas : WallCanvas := by
  intro r A e wide room
  refine ⟨wide, ?_, ?_, ?_, ?_, sideBox r A e wide room, neighbor e wide room,
    endRow e wide room, sideAttach r A e wide room⟩
  · unfold length
    split <;> omega
  · intro P
    have point := (wallPoints r).1 P
    unfold Point at point
    unfold depth size insideOf along length
    split_ifs <;> omega
  · intro j
    have step := (wallSteps r (lo r j) (hi r j)).mp ⟨j,rfl,rfl⟩
    unfold close depth size insideOf
    split_ifs <;> omega
  intro x y hx ux hy uy
  obtain ⟨P,px,py,_⟩ := realize e room x y hx ux hy uy
  exact ⟨P,px,py⟩

end GroupOptimization.GeneralDeltaIP.Perimeter
