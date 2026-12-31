import GeneralDeltaIP.HeightErase.Zones

/-! # Erasing heights by a margin-dependent distance threshold -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Terrain

open Finset Matrix Module Function
open Gain
open GroupOptimization.GeneralDeltaIP.Flow
open scoped Classical

variable {n N h k r a d : ℕ}

namespace Atlas

variable {H : ℕ} {δ : ℝ} {D : Atlas n} {B : Finset D.V} {p : D.V → ℝ} {u v : D.V}

private theorem flipErase (st : D.G.Stable B) (odd : D.Odd p) (h : D.erase B H δ p v) :
    D.erase B H δ p (D.G.rev v) := by
  obtain ⟨m,h,near⟩ := h
  exact ⟨m,by simpa [odd v] using h,near.flip st⟩

private theorem propagate (edge : D.G.adj u v) (gap : δ + |p v| ≤ |p u|)
    (fromU : D.erase B H δ p u) : D.erase B H δ p v := by
  obtain ⟨m,price,near⟩ := fromU
  exact ⟨m+1,by push_cast; linarith,near.next edge⟩

private theorem order (pos : 0 < δ) (odd : D.Odd p)
    (edge : D.G.rev u ≠ u → D.G.rev v ≠ v → u = v ∨ D.G.adj u v)
    (le : δ ≤ p u - p v) :
    D.reset B H δ p v ≤ D.reset B H δ p u := by
  have free (w : D.V) (nz : p w ≠ 0) : D.G.rev w ≠ w := by
    intro eq
    have h := odd w
    rw [eq] at h
    exact nz (by linarith)
  have ne : u ≠ v := by rintro rfl; linarith
  unfold reset
  split_ifs with hv hu hu
  · exact le_rfl
  · by_contra! h
    have neg : p v < 0 := by linarith
    have adj := (edge (free _ h.ne) (free _ neg.ne)).resolve_left ne
    apply hu
    apply propagate (D.G.symm adj) _ hv
    rw [abs_of_neg h,abs_of_neg neg]
    linarith
  · by_contra! h
    have hp : 0 < p u := by linarith
    have adj := (edge (free _ hp.ne') (free _ h.ne')).resolve_left ne
    apply hv
    apply propagate adj _ hu
    rw [abs_of_pos h,abs_of_pos hp]
    linarith
  linarith

private theorem eraseIn (loc : D.Local) (st : D.G.Stable B) (odd : D.Odd p)
    (bound : ∀ w, |p w| ≤ H) {i : D.I} (hit : D.touches B (2*H) i)
    (site : D.sites i v) : D.reset B H δ p v = 0 := by
  unfold reset
  by_cases f : D.G.rev v = v
  · have h := odd v
    rw [f] at h
    simp [show p v = 0 by linarith]
  exact ite_eq_left ⟨0,by simpa using bound v,spread loc st hit site f⟩

private theorem keepOut (pos : 0 < δ) (odd : D.Odd p)
    {i : D.I} (outside : ¬ D.touches B (reach H δ) i)
    (site : D.sites i v) : D.reset B H δ p v = p v := by
  by_cases f : D.G.rev v = v
  · have h := odd v
    rw [f] at h
    simp [reset,show p v = 0 by linarith]
  apply ite_eq_right
  rintro ⟨m,price,near⟩
  have le : m ≤ ⌊(H : ℝ) / δ⌋₊ :=
    Nat.le_floor ((le_div_iff₀ pos).mpr (by linarith [abs_nonneg (p v)]))
  exact outside ⟨v,site,f,near.mono (Nat.add_le_add_left le _)⟩

end Atlas

theorem reset : Reset := by
  intro n H D B δ p loc st pos odd bound
  constructor
  · intro v
    have eq : D.erase B H δ p (D.G.rev v) ↔ D.erase B H δ p v :=
      ⟨fun h ↦ by simpa [D.G.inv v] using Atlas.flipErase st odd h,Atlas.flipErase st odd⟩
    simp only [Atlas.reset,eq,odd v]
    split <;> simp
  · intro v
    unfold Atlas.reset
    split
    · simp
    exact bound v
  · intro j hit
    rw [Atlas.value,Atlas.eraseIn loc st odd bound hit (loc.ends j).1,
      Atlas.eraseIn loc st odd bound hit (loc.ends j).2,sub_self]
  · intro j outside
    rw [Atlas.value,Atlas.keepOut pos odd outside (loc.ends j).1,
      Atlas.keepOut pos odd outside (loc.ends j).2,Atlas.value]
  · intro j h
    exact sub_nonneg.mpr (Atlas.order pos odd (loc.link j) h)
  intro j h
  apply sub_nonpos.mpr
  refine Atlas.order pos odd (fun fr fl ↦ (loc.link j fl fr).imp Eq.symm D.G.symm) ?_
  unfold Atlas.value at h
  linarith

end GroupOptimization.GeneralDeltaIP.Terrain
