import GeneralDeltaIP.FarmRound.Table
import GeneralDeltaIP.LayerBonus.Results
import GeneralDeltaIP.SortedScore.Results
import GeneralDeltaIP.Threshold.Basic

/-! # Reading optimum prices and private words on a rounding cube -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Terrain.Sorted.Cube

open Finset
open scoped Classical

open Stable Stable.Clause GroupOptimization.GeneralDeltaIP.Terrain.Sorted.Cubic Matrix GroupSFM GroupSFM.Machine

variable {n s p q k : ℕ} {F : Farm n s} {select : Site.Selector}
  {y : Fin n → ℤ} {H : Type} [AddCommGroup H] {γ : ∀ i, Fin (F.N i) → H} {a : H}

variable {i : Fin s} {t : Bits} {b : Fin n → Bool}

theorem live_iff (ok : F.Valid) (sel : SelGood select) :
    live F select y i t ↔ (F.site i).feasible (choice (F.path i) y t) := by
  unfold live entry
  rw [(sel _ _ (ok i)).iff_exists]
  simp [Site.feasible]

theorem raw_score (ok : F.Valid) (sel : SelGood select) (ht : live F select y i t) :
    raw F select y i t = (F.site i).score (choice (F.path i) y t) := by
  have o := sel (F.site i) (choice (F.path i) y t) (ok i)
  refine (o.accepts ht).le_score.antisymm ?_
  obtain ⟨x,hx,e⟩ := Site.attained ((live_iff ok sel).mp ht)
  exact e.ge.trans (o.best x hx trivial)

theorem raw_bound (ok : F.Valid) (sel : SelGood select) (ht : live F select y i t) :
    |raw F select y i t| ≤ budget (F.site i).w := by
  have hx := ((sel _ _ (ok i)).accepts ht).1
  unfold raw dotProduct budget
  refine (abs_sum_le_sum_abs _ _).trans ?_
  apply sum_le_sum
  intro j _
  rcases hx.binary j with x | x <;>
    simp [entry, x]

theorem word_eq (F : Farm n s) (select : Site.Selector) (y : Fin n → ℤ)
    (b : Fin n → Bool) (i : Fin s) :
    word F select y b i = (entry F select y i (localBits (F.path i) b)).x := by
  simp [word, Farm.baseline, place_roundAt, entry]

theorem ready_iff (ok : F.Valid) (sel : SelGood select) :
    ready F select y b ↔ F.accepts (roundAt y b) (word F select y b) := by
  constructor
  · intro h i
    rw [place_roundAt, word_eq]
    exact (sel _ _ (ok i)).accepts (h i)
  intro h i
  rw [live_iff ok sel, ← place_roundAt]
  exact ⟨_,h i⟩

theorem live_zero (ok : F.Valid) (sel : SelGood select) (legal : F.Legal y)
    (i : Fin s) : live F select y i (fun _ ↦ false) := by
  rw [live_iff ok sel]
  suffices choice (F.path i) y (fun _ ↦ false) = layer 2 (place (F.path i) y) 0 from
    this.symm ▸ (legal i).1
  funext j
  simp [choice,layer]

theorem meet_join (A : Placement n) (y : Fin n → ℤ) (u v : Bits) :
    choice A y (u ⊓ v) = choice A y u ⊓ choice A y v ∧
    choice A y (u ⊔ v) = choice A y u ⊔ choice A y v := by
  constructor <;> funext j <;> cases hu : u j <;> cases hv : v j <;>
    simp [choice,hu,hv] <;> omega

theorem live_order (ok : F.Valid) (sel : SelGood select) (u v : Bits)
    (hu : live F select y i u) (hv : live F select y i v) :
    live F select y i (u ⊓ v) ∧ live F select y i (u ⊔ v) ∧
      raw F select y i u + raw F select y i v ≤
        raw F select y i (u ⊓ v) + raw F select y i (u ⊔ v) := by
  obtain ⟨ha,hb,hc⟩ := Site.supermodular (ok i) ((live_iff ok sel).mp hu)
    ((live_iff ok sel).mp hv)
  obtain ⟨ea,eb⟩ := meet_join (F.path i) y u v
  rw [← ea] at ha hc
  rw [← eb] at hb hc
  have a := (live_iff ok sel).mpr ha
  have d := (live_iff ok sel).mpr hb
  refine ⟨a,d,?_⟩
  rw [raw_score ok sel hu, raw_score ok sel hv, raw_score ok sel a, raw_score ok sel d]
  exact hc

end GroupOptimization.GeneralDeltaIP.Terrain.Sorted.Cube
