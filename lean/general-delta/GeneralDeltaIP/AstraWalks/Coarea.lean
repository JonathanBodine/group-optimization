import GeneralDeltaChallenges.AstraWalksLift
import GeneralDeltaIP.AstraWalks.Dual

/-! # Weighted cut testing and capacitated routings -/

noncomputable section
namespace GroupOptimization.GeneralDeltaIP.AstraWalks

open Finset Matrix GeneralDeltaIP.Flow Flow.Cone
open scoped Classical

variable {V I : Type} [Fintype I] [Fintype V] (f : I → Dart V)

def dropAt (p : V → ℝ) (d : Dart V) := p d.tail.1 - p d.head.1

theorem axis_sum (p : V → ℝ) (d : Dart V) :
    ∑ v, p v * (axis d v : ℝ) = dropAt p d := by
  simp [axis,dropAt,mul_sub,mul_ite,sum_sub_distrib]

private theorem coarea (w : I → ℝ)
    (cuts : ∀ S, 0 ≤ ∑ i, if crosses S (f i) then w i else 0)
    (r : Finset ℝ) (p : V → ℝ) (hp : ∀ v, p v ∈ r) :
    0 ≤ ∑ i, w i * |dropAt p (f i)| := by
  by_cases large : 1 < r.card
  · have ne : r.Nonempty := card_pos.mp (by omega)
    let m := r.max' ne
    let t := r.erase m
    have hm : m ∈ r := max'_mem _ _
    have sz : t.card < r.card := card_erase_lt_of_mem hm
    have nt : t.Nonempty := card_pos.mp (by unfold t; rw [card_erase_of_mem hm]; omega)
    let k := t.max' nt
    have lk : k < m :=
      (le_max' r k (mem_of_mem_erase (max'_mem t nt))).lt_of_ne
        ((mem_erase.mp (max'_mem t nt)).1)
    let S := univ.filter fun v ↦ p v = m
    let q (v : V) := if p v = m then k else p v
    have hq (v : V) : q v ∈ t := by
      unfold q
      split
      · exact max'_mem t nt
      · exact mem_erase.mpr ⟨by assumption,hp v⟩
    have lower (v : V) (h : p v ≠ m) : p v ≤ k := le_max' t _ (mem_erase.mpr ⟨h,hp v⟩)
    have step (i : I) : w i * |dropAt p (f i)| =
        w i * |dropAt q (f i)| + (m-k) * (if crosses S (f i) then w i else 0) := by
      let u := (f i).tail.1
      let v := (f i).head.1
      by_cases a : p u = m <;> by_cases b : p v = m
      · simp [dropAt,crosses,q,S,show p (f i).tail.1 = m from a,show p (f i).head.1 = m from b]
      · have h := lower v b
        change p (f i).head.1 ≤ k at h
        simp [dropAt,crosses,q,S,show p (f i).tail.1 = m from a,show p (f i).head.1 ≠ m from b,
          abs_of_nonneg (sub_nonneg.mpr (h.trans lk.le)),abs_of_nonneg (sub_nonneg.mpr h)]
        ring
      · have h := lower u a
        change p (f i).tail.1 ≤ k at h
        simp [dropAt,crosses,q,S,show p (f i).tail.1 ≠ m from a,show p (f i).head.1 = m from b,
          abs_of_nonpos (sub_nonpos.mpr (h.trans lk.le)),abs_of_nonpos (sub_nonpos.mpr h)]
        ring
      · simp [dropAt,crosses,q,S,show p (f i).tail.1 ≠ m from a,show p (f i).head.1 ≠ m from b]
    simp_rw [step,sum_add_distrib,← mul_sum]
    exact add_nonneg (coarea w cuts t q hq) (mul_nonneg (sub_nonneg.mpr lk.le) (cuts S))
  have same (d : Dart V) : dropAt p d = 0 :=
    sub_eq_zero.mpr (card_le_one.mp (le_of_not_gt large) _ (hp _) _ (hp _))
  simp [same]
termination_by r.card

theorem priceCut {z : I → ℝ} (h : RealCuts f z) (e : I) (p : V → ℝ) :
    |dropAt p (f e)| * z e ≤ ∑ i, |dropAt p (f i)| * capAt z e i := by
  let w (i : I) := capAt z e i - if e = i then z e else 0
  have cuts (S : Finset V) : 0 ≤ ∑ i, if crosses S (f i) then w i else 0 := by
    have eq (i : I) : (if crosses S (f i) then w i else 0) =
        (if crosses S (f i) then z i else 0) -
        (if e = i then (if crosses S (f e) then 2*z e else 0) else 0) := by
      by_cases h : e = i
      · subst i
        simp [w,capAt]
        split <;> ring
      simp [w,capAt,h]
    simp_rw [eq,sum_sub_distrib]
    rw [sum_ite_eq,ite_eq_left (mem_univ _)]
    split
    · exact sub_nonneg.mpr (h.2.2 _ _ (by assumption))
    · exact sub_nonneg.mpr (sum_nonneg fun i _ ↦ by split; exact h.1 i; exact le_rfl)
  have b := coarea f w cuts (univ.image p) p (fun v ↦ mem_image_of_mem p (mem_univ v))
  simpa [w,sub_mul,ite_mul,sum_sub_distrib,mul_comm] using b

end GroupOptimization.GeneralDeltaIP.AstraWalks
