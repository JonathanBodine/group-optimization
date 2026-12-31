import GeneralDeltaChallenges.TrackChoices

/-! # Independent choices of the surviving step of each subdivided edge -/

namespace GroupOptimization.GeneralDeltaIP.Tracks

open Subdivision
open scoped Classical

variable {E V W R : Type} {a z : E → V} {D : E → ℕ} {x : R → Nodes V D}
    {q : (R → Bool) → V → W} {l : R → Bool → W}

private def side {n : ℕ} (u v : V) (d : Fin (n+1)) (j : Fin n) : V :=
  if j.val < d.val then u else v

/-- Moving the cut past one internal vertex leaves every other vertex on its
original side. -/
private theorem fixed_side {n : ℕ} (u v : V) (j k : Fin n) (ne : k ≠ j)
    (d : Fin (n+1)) (adj : d = j.succ ∨ d = j.castSucc) :
    side u v d k = side u v j.castSucc k := by
  rcases adj with rfl | rfl
  · have neq : k.val ≠ j.val := fun h ↦ ne (Fin.ext h)
    simp only [side,Fin.val_succ,Fin.val_castSucc]
    split <;> split <;> first | rfl | omega
  · rfl

private theorem choose_step (iso : Isolated a z D x) (ends : MatchEnds a z D x q l) (e : E) :
    ∃ c : (R → Bool) → Fin (D e + 1),
      (∀ b (k : Fin (D e)), Sum.inr ⟨e,k⟩ ∉ Set.range x →
        q b (side (a e) (z e) (c b) k) =
          q (fun _ ↦ false) (side (a e) (z e) (c (fun _ ↦ false)) k)) ∧
      ∀ b i (k : Fin (D e)), x i = Sum.inr ⟨e,k⟩ →
        q b (side (a e) (z e) (c b) k) = l i (b i) := by
  by_cases hit : ∃ i, ∃ j : Fin (D e), x i = Sum.inr ⟨e,j⟩
  · obtain ⟨i,j,hj⟩ := hit
    have uniq (r : R) (hr : Touch a z D e (x r)) : r = i :=
      iso.2 e r i hr (.inr (.inr ⟨j,hj⟩))
    have clean (v : V) (hv : v = a e ∨ v = z e) : Sum.inl v ∉ Set.range x := by
      rintro ⟨r,hr⟩
      obtain rfl := uniq r (by rw [hr]; rcases hv with rfl | rfl <;> simp [Touch])
      exact Sum.inl_ne_inr (hr.symm.trans hj)
    let c (b : R → Bool) := if q b (a e) = l i (b i) then j.succ else j.castSucc
    have adj (b) : c b = j.succ ∨ c b = j.castSucc := by
      unfold c
      split <;> simp
    refine ⟨c,?_,?_⟩
    · intro b k hk
      have ne : k ≠ j := by rintro rfl; exact hk ⟨i,hj⟩
      rw [fixed_side _ _ j k ne _ (adj b),fixed_side _ _ j k ne _ (adj _)]
      apply ends.1
      apply clean
      unfold side
      split <;> simp
    intro b r k hk
    obtain rfl := uniq r (.inr (.inr ⟨k,hk⟩))
    have eq : k = j := eq_of_heq (Sigma.mk.inj (Sum.inr.inj (hk.symm.trans hj))).2
    subst k
    unfold c
    split
    · rename_i h
      simpa [side] using h
    · rename_i h
      have other : q b (z e) = l r (b r) := by
        rcases ends.2.2 b r e j hj with ⟨ha,hz⟩ | ⟨ha,hz⟩ <;>
          cases val : b r <;> rw [val] at h <;> first | exact hz | exact (h ha).elim
      simpa [side] using other
  have clean : Sum.inl (a e) ∉ Set.range x ∨ Sum.inl (z e) ∉ Set.range x := by
    by_contra! both
    obtain ⟨⟨i,hi⟩,⟨r,hr⟩⟩ := both
    obtain rfl := iso.2 e i r (.inl hi) (.inr (.inl hr))
    exact iso.1 e (Sum.inl.inj (hi.symm.trans hr))
  obtain ⟨d,hd⟩ : ∃ d : Fin (D e + 1), ∀ k : Fin (D e),
      Sum.inl (side (a e) (z e) d k) ∉ Set.range x := by
    rcases clean with ha | hz
    · exact ⟨Fin.last _,fun k ↦ by simpa [side,k.isLt] using ha⟩
    · exact ⟨0,fun k ↦ by simpa [side] using hz⟩
  exact ⟨fun _ ↦ d,fun b k _ ↦ ends.1 b _ (hd k),
    fun _ i k hk ↦ (hit ⟨i,k,hk⟩).elim⟩

theorem pathChoices : PathChoices := by
  intro E V W R a z D x q l iso ends
  choose c fixed chosen using choose_step iso ends
  refine ⟨fun b e ↦ c e b,?_,?_⟩
  · rintro b (v | ⟨e,k⟩) hv
    · exact ends.1 b v hv
    · exact fixed e b k hv
  intro b i
  cases h : x i with
  | inl v => exact ends.2.1 b i v h
  | inr t =>
    obtain ⟨e,k⟩ := t
    exact chosen e b i k h

end GroupOptimization.GeneralDeltaIP.Tracks
