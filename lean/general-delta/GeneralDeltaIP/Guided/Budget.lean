import GeneralDeltaIP.Guided.Translation
import GeneralDeltaIP.Uniform.Solver

/-! # Charging the comparison to the original equation instance

Row independence limits the number of extra rows. Total unimodularity
bounds each extra register by three bits. The other large registers
appear verbatim in the original input.
-/

namespace GroupOptimization.GeneralDeltaIP.Pricing.Guided.Request

open GroupSFM GroupSFM.Machine GroupConstrainedIP

variable {D g k a : ℕ} (R : Request D g k a)

def budget := R.J.size + R.J.input.width

private theorem rows : R.h ≤ R.J.n := by
  simpa using R.ok.basis.fintype_card_le_finrank

private theorem comparison_width : (Value.integerMatrix R.T).width ≤ 3 := by
  refine Finset.sup_le fun i _ ↦ Value.rats_width fun j ↦ ?_
  obtain ⟨u,hu⟩ := R.ok.tu.apply i j
  rw [← hu]
  cases u <;> decide

private theorem box_width : R.box.input.width ≤ 3 := by
  refine max_le (Value.rats_width fun j ↦ ?_) (Value.rats_width fun j ↦ ?_)
  · rcases R.ok.pins j with ⟨l,_⟩ | ⟨l,_⟩ | ⟨l,_⟩ <;>
      simp only [box,l,Option.getD_some] <;> decide
  rcases R.ok.pins j with ⟨_,u⟩ | ⟨_,u⟩ | ⟨_,u⟩ <;>
    simp only [box,u,Option.getD_some] <;> decide

theorem query_width : R.query.width ≤ R.budget + 3 := by
  have small : 3 ≤ R.budget + 3 := Nat.le_add_left ..
  have orig : R.J.input.width ≤ R.budget + 3 :=
    (Nat.le_add_left ..).trans (Nat.le_add_right ..)
  simp only [Center.Data.input,Value.fractions,Value.width,max_le_iff] at orig
  obtain ⟨hl,hm,hb,_,_,hc,_⟩ := orig
  have unit : (Seed.seed true).width ≤ 3 := by decide
  exact max_le (unit.trans small) (max_le (max_le hm hb)
    (max_le (R.comparison_width.trans small) (max_le hl (max_le (R.box_width.trans small) hc))))

theorem input_words :
    Time (@budget D g k a) (fun R ↦ R.input.words) := by
  let N := @budget D g k a
  have size : Time N (fun R ↦ R.J.size) := Small.base.mono fun _ ↦ Nat.le_add_right ..
  have cols : Time N (fun R ↦ R.J.n) := size.mono fun R ↦ by unfold Center.Data.size; omega
  have count : Time N (fun R ↦ R.h) := cols.mono rows
  have original : Time N (fun R ↦ R.J.input.words) := by
    obtain ⟨b,hb⟩ := Time.bound centerInputWords
    exact ((size.add (.const 2)).pow b).mono fun R ↦ hb R.J
  have table := ((count.mul ((cols.add cols).add (.const 1))).add count).add (.const 1)
  simp only [input,Value.integerMatrix,Value.words,Value.integerVector,Value.rats_words,
    Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul]
  exact (original.add table).add (.const 1)

end GroupOptimization.GeneralDeltaIP.Pricing.Guided.Request
