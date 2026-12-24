import TrimodularIP.RepresentativeCode.Switch

/-! # Choosing a pair of color classes from the recorded lifts -/

set_option autoImplicit false
noncomputable section

namespace GroupOptimization.TrimodularIP.RepresentativeCode

open Matrix Finset Circuits Representatives Polyhedra IP GroupConstrainedIP GroupSFM GroupSFM.Machine
open scoped Classical

variable {m n p : ℕ} {M : Mat ℤ m n}


def Third (I : Finset (Fin n)) (r : Fin n → ℤ) (c : Fin n → Fin p)
    (Z : Mat ℤ m n) (d : Fin p) := p = 3 → ∀ i, colorRow I r c d ⬝ᵥ Z i = 0

variable {Ω : Type*} {E : Env Ω} {m n p : Ω → ℕ}
    {A : ∀ u, Mat ℚ (m u) (n u)} {I : ∀ u, Finset (Fin (n u))}
    {c : ∀ u, Fin (n u) → Fin (p u)} {a b : ∀ u, Fin (p u)}
    {L : ∀ u, Fin (n u) → Fin (n u)} {σ : ∀ u, Fin (n u) → ℤ}
    {Z : ∀ u, Mat ℤ (m u) (n u)} {r : ∀ u, Fin (n u) → ℤ} {d : ∀ u, Fin (p u)}

theorem colorCode (hp : SP E (fun u ↦ .idx (p u))) (hI : SP E (fun u ↦ .mask (I u)))
    (hr : SP E (fun u ↦ .integerVector (r u)))
    (hc : SP E (fun u ↦ .indices fun j ↦ (c u j).val))
    (hd : SP E (fun u ↦ .idx (d u).val)) :
    SP E (fun u ↦ .integerVector (colorRow (I u) (r u) (c u) (d u))) := by
  refine hr.len.vector fun D l hi ↦ ?_
  have hm := (hI.pull l).mem hi
  have hm' := hm.conj (((hc.pull l).indexAt hi).eqFin (hd.pull l))
  have g := (hm.iteQ (Run.oneQ D) (Run.zeroQ D)).addQ ((hr.pull l).entry hi)
  exact (g.subQ ((hp.pull l).castQ.mulQ (hm'.iteQ (Run.oneQ D) (Run.zeroQ D)))).congr
    fun u ↦ by simp [colorRow,Representatives.gain,indicatorRow,part]

theorem thirdCode (hp : SP E (fun u ↦ .idx (p u))) (hI : SP E (fun u ↦ .mask (I u)))
    (hr : SP E (fun u ↦ .integerVector (r u)))
    (hc : SP E (fun u ↦ .indices fun j ↦ (c u j).val))
    (hz : SP E (fun u ↦ .integerMatrix (Z u))) (hd : SP E (fun u ↦ .idx (d u).val)) :
    SP E (fun u ↦ .bit (decide (Third (I u) (r u) (c u) (Z u) (d u)))) := by
  have h := colorCode hp hI hr hc hd
  have h3 := hp.eq (Run.const E 3)
  refine (h3.imp (hz.len.all (R := fun u i ↦ colorRow (I u) (r u) (c u) (d u) ⬝ᵥ Z u i = 0)
    ?_)).iff fun _ ↦ Iff.rfl
  intro D l hi
  exact (((h.pull l).dot ((hz.pull l).line hi)).eqQ (Run.zeroQ D)).iff fun u ↦ by
    rw [← Int.cast_inj (α := ℚ)]
    simp only [dotProduct,Int.cast_sum,Int.cast_mul,Int.cast_zero]

theorem chooseThird (hp : SP E (fun u ↦ .idx (p u))) (hI : SP E (fun u ↦ .mask (I u)))
    (hr : SP E (fun u ↦ .integerVector (r u)))
    (hc : SP E (fun u ↦ .indices fun j ↦ (c u j).val))
    (hz : SP E (fun u ↦ .integerMatrix (Z u)))
    (ex : ∀ u, ∃ d, Third (I u) (r u) (c u) (Z u) d) :
    SP E (fun u ↦ .idx (Machine.pick (ex u)).val) := by
  refine hp.selectIndex (R := fun u j ↦ Third (I u) (r u) (c u) (Z u) j) ex ?_
  intro D l hi
  exact thirdCode (hp.pull l) (hI.pull l) (hr.pull l) (hc.pull l) (hz.pull l) hi

theorem chooseOther (hp : SP E (fun u ↦ .idx (p u))) (hd : SP E (fun u ↦ .idx (d u).val))
    (h : ∀ u, p u = 2 ∨ p u = 3) :
    ∃ a b : ∀ u, Fin (p u), SP E (fun u ↦ .idx (a u).val) ∧ SP E (fun u ↦ .idx (b u).val) ∧
      ∀ u, a u ≠ b u ∧ (p u = 3 → d u ≠ a u ∧ d u ≠ b u) := by
  have ex {k : ℕ} (hk : k = 2 ∨ k = 3) (d : Fin k) : ∃ a : Fin k, d ≠ a := by
    rcases hk with rfl|rfl <;> fin_cases d <;> decide
  have ea (u) := ex (h u) (d u)
  let a := fun u ↦ Machine.pick (ea u)
  have ha : SP E (fun u ↦ .idx (a u).val) := hp.selectIndex (R := fun u j ↦ d u ≠ j)
    ea (fun _ l hi ↦ ((hd.pull l).eqFin hi).neg)
  have ex' {k : ℕ} (hk : k = 2 ∨ k = 3) (a d : Fin k) :
      ∃ b : Fin k, a ≠ b ∧ (k = 3 → d ≠ b) := by
    rcases hk with rfl|rfl <;> fin_cases d <;> fin_cases a <;> decide
  have eb (u) := ex' (h u) (a u) (d u)
  refine ⟨a,fun u ↦ Machine.pick (eb u),ha,?_,fun u ↦ ⟨(Machine.pick_spec (eb u)).1,
    fun h3 ↦ ⟨Machine.pick_spec (ea u),(Machine.pick_spec (eb u)).2 h3⟩⟩⟩
  refine hp.selectIndex (R := fun u j ↦ a u ≠ j ∧ (p u = 3 → d u ≠ j)) eb ?_
  intro D l hi
  exact ((ha.pull l).eqFin hi).neg.conj
    (((hp.pull l).eq (Run.const D 3)).imp ((hd.pull l).eqFin hi).neg)

end GroupOptimization.TrimodularIP.RepresentativeCode
