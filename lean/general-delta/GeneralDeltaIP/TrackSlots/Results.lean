import GeneralDeltaChallenges.TrackFringe
import GeneralDeltaIP.TrackWallMesh.Results
import GeneralDeltaIP.TrackTents.Results

/-! # Independent choices of adjacent wall columns -/

namespace GroupOptimization.GeneralDeltaIP.Tracks

open Wall

private def offset (x : ℕ) := 8 * (x/8 + 2) - x

/-- An internal mark keeps both endpoints fixed. Its upper endpoint
occupies the left slot on vertical links and the right slot on horizontal links. -/
private def raised {r : ℕ} (D : Link r → ℕ) (x : Mark D) (c : Bool) : Bool :=
  Sum.elim (fun _ ↦ !c) (fun e ↦ decide (col (lo r e.1) = col (hi r e.1))) x

theorem measuredSlots : MeasuredSlots := by
  intro R _ r D x tall wide clear room
  let P (i) := owner D (x i)
  let u (i) := col (P i)
  let v (i) := row (P i)
  have spread : Spread u v (16+2) := by
    intro i j near
    apply clear.2
    change within 160 (u i) (v i) (u j) (v j)
    unfold within close at *
    omega
  have size (i) : 0 < offset (u i) ∧ offset (u i) ≤ 16 := by unfold offset; omega
  obtain ⟨f,slopes,peak,near,stable⟩ := tents 16 u v (offset ∘ u) spread size
  let c (b : R → Bool) (i) := raised D (x i) (b i)
  let X (b : R → Bool) (Q : Site r) :=
    band (width r) 16 (f (c b)) (col Q) (row Q)
  have fit (i) : 160 ≤ u i ∧ u i/8 + 1 - 16 + 1 ≤ width r := ⟨(clear.1 i).1,room i⟩
  have center (b i) : X b (P i) = leftSlot (P i) + if c b i then 1 else 0 := by
    change min (width r) ((u i + f (c b) (u i) (v i))/8 - 16) =
      u i/8 + 1 - 16 + _
    rw [peak,Function.comp_apply]
    have := fit i
    unfold offset
    split <;> omega
  have next (b i) (Q : Site r) (step : (u i + 1 = col Q ∧ v i = row Q) ∨
      (u i = col Q ∧ v i + 1 = row Q)) :
      X b Q = leftSlot (P i) + if u i = col Q then 0 else 1 := by
    have closeQ : within 1 (col Q) (row Q) (u i) (v i) := by unfold within close; omega
    change min (width r) ((col Q + f (c b) (col Q) (row Q))/8 - 16) =
      u i/8 + 1 - 16 + _
    rw [near _ i _ _ closeQ (by omega),Function.comp_apply]
    have := fit i
    unfold offset
    split <;> omega
  refine ⟨X,fun b ↦ wallMesh r _ _ _ tall wide (slopes (c b)),
    fun b ↦ ⟨_,slopes (c b),rfl⟩,?_,?_,?_⟩
  · intro b Q off
    have same (i) (hx : col Q = u i) (hy : row Q = v i) :
        c b i = c (fun _ ↦ false) i := by
      have eq := (wallPoints r).2.2 Q (P i) hx hy
      cases h : x i with
      | inl T =>
        have et : Q = T := by simpa [P,h,owner] using eq
        exact (off ⟨i,et.symm ▸ h⟩).elim
      | inr e => simp [c,h,raised]
    unfold X band
    rw [stable _ _ _ _ same]
  · intro b i Q h
    have eq : P i = Q := by simp [P,h,owner]
    change X b Q = leftSlot (P i) + _
    rw [← eq,center]
    cases bit : b i <;> simp [c,h,raised,bit]
  intro b i e j h
  have eq : P i = lo r e := by simp [P,h,owner]
  have step := (wallSteps r (lo r e) (hi r e)).mp ⟨e,rfl,rfl⟩
  have step' : (u i + 1 = col (hi r e) ∧ v i = row (hi r e)) ∨
      (u i = col (hi r e) ∧ v i + 1 = row (hi r e)) := by
    unfold u v
    rw [eq]
    exact step.imp_right (fun h ↦ ⟨h.1,h.2.1⟩)
  have first := center b i
  have last := next b i (hi r e) step'
  have bit : c b i = decide (u i = col (hi r e)) := by
    simp [c,h,raised,u,eq]
  rw [bit,eq] at first
  rw [eq] at last
  simp only [show owner D (x i) = lo r e from eq,first,last]
  by_cases vert : u i = col (hi r e) <;> simp [vert]

theorem wallSlots : WallSlots := by
  intro R _ r D x tall wide clear room
  obtain ⟨X,mesh,_,ends⟩ := measuredSlots r D x tall wide clear room
  exact ⟨X,mesh,ends⟩

end GroupOptimization.GeneralDeltaIP.Tracks
