import GeneralDeltaIP.WordExchange.Types
import GeneralDeltaIP.WordToggle.Results
import GeneralDeltaIP.WordApprox.Results
import GeneralDeltaIP.WordQuota.Results
import GeneralDeltaIP.WordTotals.Results
import GeneralDeltaIP.WordSplit.Results

/-!
# A proper cut by rounding a bounded number of parts

First bound the number of gain types using two-part exchanges. Apply the
rounding hypothesis again, now at that type bound. This time it corrects
the small discrepancies of the selected counts. Neither the contents nor
the gain coordinates enter the choice of the threshold.
-/

namespace GroupOptimization.GeneralDeltaIP.Gain

open Finset Matrix

theorem binary_of_parts {a d : ℕ} (round : UnionRounding a d) (types : BoundedTypes a d) :
    ∃ B, 0 < B ∧ BinarySplitting a d B := by
  obtain ⟨K,t⟩ := types
  obtain ⟨ε,L,hε,hL,small⟩ := round K
  obtain ⟨B,hB,approx⟩ := approximate_counts K L hL ε hε
  refine ⟨B,hB,?_⟩
  intro N h r T W hr stack z p q n hz ht hp hw hn
  have pos : 0 < n := hB.trans hn
  have nz : z ≠ 0 := by
    intro e
    have hh := congrArg (fun v ↦ q ⬝ᵥ v) hw
    simp only [e,mulVec_zero,dotProduct_zero,dotProduct_smul,hp,smul_eq_mul,mul_one] at hh
    omega
  obtain ⟨m,f,hf,count⟩ := t T W hr stack z hz ht nz
  let S := univ.image (readings W f)
  let g : Fin m → S := fun i ↦ ⟨_,mem_image_of_mem (readings W f) (mem_univ i)⟩
  have size : Fintype.card S ≤ K := by rw [Fintype.card_coe]; exact count
  let mult := fun y ↦ (univ.filter (fun i ↦ g i = y)).card
  obtain ⟨j,b,hj,lt,dvd,close⟩ := approx size mult n hn
  have proper : (j : ℝ) / n < 1 := by
    rw [div_lt_one (by positivity : (0 : ℝ) < n)]
    exact_mod_cast lt
  obtain ⟨A,s,x,signs,bound,box,selected,errors⟩ := quota g b ((j : ℝ) / n) ε
    (by positivity) proper hε (fun y ↦ (close y).1) (fun y ↦ (close y).2.2)
  have total : ∑ i, readings W f i = (n : ℤ) • p := by
    rw [← hw,← hf.total,mulVec_sum]
    rfl
  obtain ⟨w,eq,read⟩ := quota_reading g Subtype.val b A s x p pos dvd
    (fun y ↦ (close y).2.1) total selected errors
  obtain ⟨v,hv,gain,sub⟩ := hf.toPartition.toggle (small T W hr stack z hz ht f hf)
    A s x w signs (bound.trans size) box read
  exact ⟨v,j,hj,lt,hv,gain.trans eq,sub⟩

theorem unionReduction : UnionReduction := fun a d round ↦
  (wordReduction a d).mpr (binary_of_parts round (typeReduction a d round))

end GroupOptimization.GeneralDeltaIP.Gain
