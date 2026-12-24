import TrimodularIP.Algorithm.BoxDisplay
import TrimodularIP.Algorithm.Transfer

/-!
# Outer search with hidden set of qualifying integer slacks (Lemma 3.5)
-/

noncomputable section

namespace GroupOptimization.TrimodularIP.UnitBox

open Matrix Circuits Margin
open scoped Classical

variable {ι : Type} [Fintype ι] {n T : ℕ} {X : UnitBox ι n} {v : Fin n → ℝ}
  {B : Matrix (Fin n) (Fin n) ℤ} {D : Matrix (X.Tight v) (Fin n) ℤ}
  {w ℓ : Fin n → ℤ} {p t : ℤ} {b : X.Tight v → ℝ}

abbrev OuterOracle (ι : Type) := (ι → ℚ) → Bool ⊕ (ι → ℚ)

def GoodOuter (X : UnitBox ι n) (ℓ : Fin n → ℤ) (t : ℤ) (T : ℕ) (q : OuterOracle ι) :=
  ∀ a, toReal a ∈ (X.boxDisplay ℓ t).feasible →
    Sound (X.hidden ℓ t) (X.TrialAnswer ℓ t T) a (q a)

theorem outer_oracle_exists (hf : Full X.Q)
    (hm : ∀ f : Fin n → ι, |(X.Q.submatrix f id).det| ≤ 3)
    (h : X.Coordinates v B D w p) (hv : X.Feasible v) (hl : Nonempty (X.Loose v))
    (hb : X.OptimalPrices v ℓ b) (hg : 0 ≤ gap ℓ t v) (T : ℕ) :
    ∃ q, X.GoodOuter ℓ t T q := by
  have aux (a : ι → ℚ) : ∃ ans, toReal a ∈ (X.boxDisplay ℓ t).feasible →
      Sound (X.hidden ℓ t) (X.TrialAnswer ℓ t T) a ans := by
    by_cases hh : toReal a ∈ (X.boxDisplay ℓ t).feasible
    · rw [box_region] at hh
      obtain ⟨x,hx,ha⟩ := hh
      obtain ⟨z,hz⟩ := rational_of_slack hf ha
      obtain ⟨r,hr⟩ := outer_reply (T := T) hf hm h hv hl hb hg hz hx ha
      exact ⟨r,fun _ ↦ hr⟩
    exact ⟨.inl false,fun he ↦ (hh he).elim⟩
  exact Classical.axiomOfChoice aux

/-- A run without an early answer certifies infeasibility. -/
def outerSearch (X : UnitBox ι n) (ℓ : Fin n → ℤ) (t : ℤ)
    (lp : ∀ y, (X.boxDisplay ℓ t).shadow.Certificate y) (q : OuterOracle ι) :=
  ((X.boxDisplay ℓ t).search lp q).getD false

theorem outerSearch_spec [Nonempty ι]
    (lp : ∀ y, (X.boxDisplay ℓ t).shadow.Certificate y)
    {q : OuterOracle ι} (ho : X.GoodOuter ℓ t T q) :
    X.TrialAnswer ℓ t T (X.outerSearch ℓ t lp q) := by
  have box (a) (ha : a ∈ (X.boxDisplay ℓ t).feasible) (i) : 0 ≤ a i ∧ a i ≤ 1 := by
    rw [box_region] at ha
    obtain ⟨x,hx,rfl⟩ := ha
    exact hx.1.1 i
  have sub : X.hidden ℓ t ⊆ (X.boxDisplay ℓ t).feasible := by
    rw [box_region]
    rintro _ ⟨x,hx,rfl⟩
    exact ⟨realVec x,⟨hx.1,hx.real⟩,rfl⟩
  have hs := (X.boxDisplay ℓ t).search_spec box sub lp ho
  unfold outerSearch
  cases e : (X.boxDisplay ℓ t).search lp q with
  | some r => rw [e] at hs; exact hs
  | none =>
    rw [e] at hs
    have he : X.hidden ℓ t = ∅ := hs
    apply trial_no
    rintro ⟨x,hx⟩
    have hm : X.slack (realVec x) ∈ X.hidden ℓ t := ⟨x,hx,rfl⟩
    rw [he] at hm
    exact hm

theorem loose_search (hf : Full X.Q)
    (hm : ∀ f : Fin n → ι, |(X.Q.submatrix f id).det| ≤ 3)
    (h : X.Coordinates v B D w p) (hv : X.Feasible v) (hl : Nonempty (X.Loose v))
    (hb : X.OptimalPrices v ℓ b) (hg : 0 ≤ gap ℓ t v) (T : ℕ) :
    ∃ lp q, X.GoodOuter ℓ t T q ∧ X.TrialAnswer ℓ t T (X.outerSearch ℓ t lp q) := by
  have _ : Nonempty ι := hl.map Subtype.val
  have hne : (X.boxDisplay ℓ t).feasible.Nonempty := by
    rw [box_region]
    exact ⟨_,v,⟨hv,sub_nonneg.mp hg⟩,rfl⟩
  obtain ⟨lp⟩ := (X.boxDisplay ℓ t).solvers hne
  obtain ⟨q,hq⟩ := outer_oracle_exists hf hm h hv hl hb hg T
  exact ⟨lp,q,hq,outerSearch_spec lp hq⟩

end GroupOptimization.TrimodularIP.UnitBox
