import GeneralDeltaChallenges.PerimeterEnds
import GeneralDeltaIP.PerimeterFill.Results

/-! # Assembling the individual cuts at scheduled end rows -/

namespace GroupOptimization.GeneralDeltaIP.Perimeter

open Switch Tracks Subdivision

variable {E V J : Type} {a z : E → V} {D : E → ℕ} {N A : ℕ} {s t : V → ℕ}
    {u : PairIndex J → ℕ} {i : PairIndex J}

private theorem same_color (sched : Schedule N u) (c d : PairIndex J → ℕ → Bool)
    (P : V) (same : ∀ i, t P = u i → c i (s P) = d i (s P)) :
    hue A u c s t P = hue A u d s t P := by
  have iff (j) : hue A u c s t P = some j ↔ hue A u d s t P = some j := by
    rw [hueEq _ _ _ _ _ _ sched,hueEq _ _ _ _ _ _ sched]
    by_cases h : t P = u j
    · simp only [chosen,same j h]
    simp [chosen,h]
  cases hc : hue A u c s t P with
  | some j => exact ((iff j).mp hc).symm
  | none =>
    cases hd : hue A u d s t P with
    | none => rfl
    | some j => exact (Option.some_ne_none j (((iff j).mpr hd).symm.trans hc)).elim

private theorem link_colors (sched : Schedule N u) (c : PairIndex J → ℕ → Bool)
    (e : E) (j : Fin (D e)) (atEnd : AtEnd s t A a z D (.inr ⟨e,j⟩) (u i))
    (cuts : (t (z e) = u i → c i (s (a e)) ≠ c i (s (z e))) ∧
      (t (z e) ≠ u i → c i (s (a e)) = false)) :
    (hue A u c s t (a e) = none ∧ hue A u c s t (z e) = some i) ∨
    (hue A u c s t (a e) = some i ∧ hue A u c s t (z e) = none) := by
  simp only [AtEnd,Sum.elim_inr] at atEnd
  obtain ⟨atA,_,fit,step⟩ := atEnd
  rw [endHue _ _ _ _ _ _ sched _ i (by omega) atA]
  rcases step with ⟨same,up⟩|⟨across,_,dist⟩
  · rw [cuts.2 (by omega)]
    obtain ⟨_,_,_,_,_,_,inner,outer⟩ := lengths _ _ sched i
    cases side : i.2
    · left
      refine ⟨rfl,(hueEq _ _ _ _ _ _ sched _ i).mpr ⟨by omega,.inl ?_⟩⟩
      rw [side] at inner
      rw [up]
      exact inner
    right
    refine ⟨rfl,vacant sched ?_⟩
    rw [side] at outer
    rw [up]
    exact outer
  rw [endHue _ _ _ _ _ _ sched _ i (by omega) across]
  have ne := cuts.1 across
  cases l : c i (s (a e)) <;> cases r : c i (s (z e)) <;>
    cases i.2 <;> simp [l,r] at ne ⊢

theorem atEnds_of_choice (choice : EndChoice) : AtEnds := by
  intro E V J a z D N A s t f u x sheet inj sched ends
  choose cut ok selected stable split using fun i ↦
    choice s t A a z D (x i) (u i) (f (u i)) i.2 (ends i)
  let c (b : PairIndex J → Bool) (i : PairIndex J) := cut i (b i)
  refine ⟨?_,fun b ↦ hue A u (c b) s t,fun b ↦
    fill a z N A s t f u _ sheet sched (fun i ↦ ok i (b i)),?_,?_,?_⟩
  · intro i
    have h := ends i
    cases eq : x i with
    | inl P =>
      rw [eq] at h
      simp only [AtEnd,Sum.elim_inl] at h
      change s P ≤ A+4
      omega
    | inr e =>
      rw [eq] at h
      simp only [AtEnd,Sum.elim_inr] at h
      change s (a e.1) ≤ A+4 ∧ s (z e.1) ≤ A+4
      omega
  · intro b P off
    apply same_color sched
    intro i atP
    apply stable i (b i)
    intro Q hit same
    have h := ends i
    rw [hit] at h
    simp only [AtEnd,Sum.elim_inl] at h
    obtain rfl := inj Q P same (h.1.trans atP.symm)
    exact off ⟨i,hit⟩
  · intro b i P hit
    have h := ends i
    rw [hit] at h
    simp only [AtEnd,Sum.elim_inl] at h
    change hue A u (c b) s t P = if b i then some i else none
    rw [endHue N A u (c b) s t sched P i (by omega) h.1]
    have eq : onEnd i.2 (c b i) (s P) = b i := selected i _ P hit
    rw [← eq]
    by_cases side : c b i (s P) = i.2 <;> simp [onEnd,side]
  intro b i e j hit
  have h := ends i
  rw [hit] at h
  exact link_colors sched (c b) e j h (split i (b i) e j hit)

end GroupOptimization.GeneralDeltaIP.Perimeter
