import GeneralDeltaChallenges.AstraDiskWall
import GeneralDeltaIP.BrickCover.Results
import GeneralDeltaIP.BrickPlace.Results
import GeneralDeltaIP.TrackWall.Results

/-! # Every elementary wall link belongs to a brick -/

set_option autoImplicit false
noncomputable section
namespace GroupOptimization.GeneralDeltaIP.Astra.Disk

open Wall BoxGrid Tracks Relations Subdivision
open scoped Classical

variable {r : ℕ}


lemma wallConnected (hr : 2 ≤ r) : Tied (lo r) (hi r) Set.univ := by
  intro w hw
  have horizontal (u v : Site r) (h : row u = row v) : w u = w v :=
    wallLine _ u v Set.univ w h (by simp) hw
  have jump (u v : Site r) (h : row u + 1 = row v) : w u = w v := by
    have hu := (wallPoints r).1 u
    have hv := (wallPoints r).1 v
    let i := if row u % 2 = 0 then 3 else 2
    have hi : i = 2 ∨ i = 3 := by unfold i; split <;> simp
    have he : (i + row u) % 2 = 1 := by unfold i; split <;> omega
    obtain ⟨x,hx,hx'⟩ := (wallPoints r).2.1 i (row u) (by unfold Point at *; split <;> omega)
    obtain ⟨y,hy,hy'⟩ := (wallPoints r).2.1 i (row v) (by unfold Point at *; split <;> omega)
    obtain ⟨e,ha,hz⟩ := (wallSteps r x y).mpr (Or.inr (by rw [hx,hx',hy,hy']; exact ⟨rfl,h,he⟩))
    have hc := hw e (Set.mem_univ _) (Set.mem_univ _)
    rw [ha,hz] at hc
    exact (horizontal u x hx'.symm).trans (hc.trans (horizontal y v hy'))
  have rise (n : ℕ) (u v : Site r) (hn : row u + n = row v) : w u = w v := by
    induction n generalizing v with
    | zero => exact horizontal _ _ hn
    | succ n ih =>
      have hu := (wallPoints r).1 u
      have hv := (wallPoints r).1 v
      obtain ⟨x,_,hx⟩ := (wallPoints r).2.1 2 (row u + n) (by unfold Point at *; split <;> omega)
      exact (ih x hx.symm).trans (jump _ _ (by omega))
  intro u _ v _
  rcases le_total (row u) (row v) with h | h
  · exact rise (row v - row u) _ _ (by omega)
  · exact (rise (row u - row v) v u (by omega)).symm

private lemma aroundHex {X : Type} (f : Fin 6 → X) (i : Fin 6)
    (h : ∀ j, j ≠ i → f j = f (j+1)) : f i = f (i+1) := by
  have step (k : Fin 6) (hk : k ≠ 0) : f (i+k) = f (i+(k+1)) := by
    rw [← add_assoc]
    exact h _ (by simpa using hk)
  exact ((step 1 (by decide)).trans ((step 2 (by decide)).trans
    ((step 3 (by decide)).trans ((step 4 (by decide)).trans
      ((step 5 (by decide)).trans (congrArg f (add_zero i))))))).symm

lemma restoreEdge (hr : 2 ≤ r) (d : Link r) (w : Bits (Site r))
    (h : ∀ e, e ≠ d → w (lo r e) = w (hi r e)) : w (lo r d) = w (hi r d) := by
  obtain ⟨v,e,hv,he⟩ := Brick.place r
  obtain ⟨j,i,rfl⟩ := Brick.cover r hr v e hv he d
  have hh := Brick.colour _ v e hv he
  have hx := aroundHex (w ∘ v j) i (by
    intro k hk
    have hw := h _ ((hh.edges j).ne hk)
    rcases hh.around j k with ⟨a,z⟩|⟨a,z⟩ <;> rw [a,z] at hw
    · exact hw
    · exact hw.symm)
  rcases hh.around j i with ⟨a,z⟩|⟨a,z⟩ <;> rw [a,z]
  · exact hx
  · exact hx.symm

theorem wallConnectivity : WallConnectivity := by
  intro r hr
  have restore (w : Bits (Site r)) (h : ∀ e, w (lo r e) = w (hi r e))
      (x y : Site r) : w x = w y :=
    wallConnected hr w (fun e _ _ ↦ h e) x (Set.mem_univ _) y (Set.mem_univ _)
  constructor
  · intro v
    obtain ⟨u,hu,_⟩ := (wallPoints r).2.1 2 1 (by unfold Point; split <;> omega)
    obtain ⟨t,ht,_⟩ := (wallPoints r).2.1 3 1 (by unfold Point; split <;> omega)
    obtain ⟨b,hb⟩ : ∃ b, b ≠ v := by
      by_cases h : u = v
      · exact ⟨t,by intro e; rw [e,← h,hu] at ht; contradiction⟩
      · exact ⟨u,h⟩
    let w : Bits (Site r) := fun i ↦ if i = v then 1 else 0
    have he : ∃ e, w (lo r e) ≠ w (hi r e) := by
      by_contra! hn
      have h := restore w hn v b
      simp [w,hb] at h
    obtain ⟨e,hne⟩ := he
    obtain ⟨f,hf,hf'⟩ : ∃ f, f ≠ e ∧ w (lo r f) ≠ w (hi r f) := by
      by_contra! hn
      exact hne (restoreEdge hr e w hn)
    have inc (j : Link r) (h : w (lo r j) ≠ w (hi r j)) : Incident v j := by
      by_contra hn
      exact h (by simp [w,(not_or.mp hn).1,(not_or.mp hn).2])
    exact ⟨e,f,hf.symm,inc e hne,inc f hf'⟩
  · intro d w h u _ v _
    have he (e : Link r) (hn : e ≠ d) : w (lo r e) = w (hi r e) := h ⟨e,hn⟩ trivial trivial
    apply restore w _ u v
    intro e
    by_cases hn : e = d
    · subst e; exact restoreEdge hr d w he
    · exact he e hn

end GroupOptimization.GeneralDeltaIP.Astra.Disk
