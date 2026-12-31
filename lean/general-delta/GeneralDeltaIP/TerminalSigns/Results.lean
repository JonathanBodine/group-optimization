import GeneralDeltaChallenges.Terminals
import GeneralDeltaIP.PortLinks.Results

namespace GroupOptimization.GeneralDeltaIP.Terminals

open Finset Matrix
open Gain.Reading GroupOptimization.GeneralDeltaIP.Flow PortLinks
open scoped Classical

variable {t : ℕ} {B : Trio t}

private theorem twice (h : Legal B) {v} (hv : v ∈ active B) :
    (B 0 v ≠ 0 ∧ B 1 v ≠ 0) ∨ (B 0 v ≠ 0 ∧ B 2 v ≠ 0) ∨ (B 1 v ≠ 0 ∧ B 2 v ≠ 0) := by
  have sum : B 2 v = B 0 v + B 1 v := congrFun h.2 v
  obtain ⟨i,hi⟩ := (mem_filter.mp hv).2
  fin_cases i
  · change B 0 v ≠ 0 at hi
    omega
  · change B 1 v ≠ 0 at hi
    omega
  · change B 2 v ≠ 0 at hi
    omega

theorem shared : Shared := by
  intro t B h v hv w hw
  rcases twice h hv with ⟨a,b⟩|⟨a,b⟩|⟨a,b⟩ <;>
    rcases twice h hw with ⟨c,d⟩|⟨c,d⟩|⟨c,d⟩
  all_goals first
    | exact ⟨0,by assumption,by assumption⟩
    | exact ⟨1,by assumption,by assumption⟩
    | exact ⟨2,by assumption,by assumption⟩

private theorem sign_cases {η : Fin t → ℤ} (sg : Signs η) (v : Fin t) :
    η v = 1 ∨ η v = -1 := abs_eq_abs.mp (by simpa using sg v)

private theorem pair {z η : Fin t → ℤ} {S : Finset (Fin t)} (hz : Simple z)
    (sg : Signs η) (ok : place S η z) {v w : Fin t} (ne : v ≠ w)
    (hv : z v ≠ 0) (hw : z w ≠ 0) :
    z = delta η v w ∨ z = -delta η v w := by
  obtain ⟨small,one⟩ := ternary hz
  have sv := abs_le.mp (one v)
  have sw := abs_le.mp (one w)
  have other (i : Fin t) (iv : i ≠ v) (iw : i ≠ w) : z i = 0 := by
    have b : ∑ j ∈ ({i,v,w} : Finset _), |z j| ≤ mass z :=
      sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ ↦ abs_nonneg _)
    simp [iv,iw,ne,abs_eq_max_neg] at b
    omega
  have two : mass z = 2 := by
    have b : ∑ j ∈ ({v,w} : Finset _), |z j| ≤ mass z :=
      sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ ↦ abs_nonneg _)
    simp [ne,abs_eq_max_neg] at b
    omega
  have bal : η v * z v + η w * z w = 0 := by
    calc
      _ = ∑ i ∈ ({v,w} : Finset _), η i * z i := by simp [ne]
      _ = η ⬝ᵥ z := by
        apply sum_subset (subset_univ _)
        intro i _ hi
        simp only [mem_insert,mem_singleton,not_or] at hi
        rw [other i hi.1 hi.2,mul_zero]
      _ = 0 := ok.2 two
  have alt : (z v = η v ∧ z w = -η w) ∨ (z v = -η v ∧ z w = η w) := by
    rcases sign_cases sg v with a|a <;> rcases sign_cases sg w with b|b <;>
      simp only [a,b,one_mul,neg_mul] at bal <;> omega
  rcases alt with ⟨a,b⟩|⟨a,b⟩
  · left
    funext i
    by_cases iv : i = v
    · simp [delta,iv,ne,a]
    by_cases iw : i = w
    · simp [delta,iw,ne.symm,b]
    simp [other i iv iw,delta,iv,iw]
  right
  funext i
  by_cases iv : i = v
  · simp [delta,iv,ne,a]
  by_cases iw : i = w
  · simp [delta,iw,ne.symm,b]
  simp [other i iv iw,delta,iv,iw]

private theorem relative {z η : Fin t → ℤ} {S : Finset (Fin t)} (hz : Simple z)
    (sg : Signs η) (ok : place S η z) {v w : Fin t} (ne : v ≠ w)
    (hv : z v ≠ 0) (hw : z w ≠ 0) :
    z v = z w ↔ η v ≠ η w := by
  rcases pair hz sg ok ne hv hw with rfl|rfl <;>
    simp [delta,ne,ne.symm] <;>
    rcases sign_cases sg v with a|a <;> rcases sign_cases sg w with b|b <;> omega

private theorem normalize (h : Legal B) {η : Fin t → ℤ} {S : Finset (Fin t)}
    (sg : Signs η) (ok : ∀ j, place S η (B j)) {a : Fin t} (ha : a ∈ active B)
    (first : ∀ b ∈ active B, a ≤ b) (v : Fin t) (hv : v ∈ active B) :
    orientation B v = η a * η v := by
  have rel : negative B v ↔ η a ≠ η v := by
    constructor
    · rintro ⟨b,hb,least,ne,j,nz,e⟩
      have ba := le_antisymm (least a ha) (first b hb)
      subst b
      exact (relative (h.1 j) sg (ok j) ne nz (e ▸ nz)).mp e
    intro diff
    have ne : a ≠ v := fun e ↦ diff (congrArg η e)
    obtain ⟨j,u,w⟩ := shared h a ha v hv
    exact ⟨a,ha,first,ne,j,u,(relative (h.1 j) sg (ok j) ne u w).mpr diff⟩
  rw [orientation,rel]
  rcases sign_cases sg a with e|e <;> rcases sign_cases sg v with d|d <;> norm_num [e,d]

theorem assign : Assign := by
  intro t B h
  have sum := h.1 2
  rw [h.2] at sum
  obtain ⟨S,η,bound,sg,p,q,r⟩ := polarize _ _ (h.1 _) (h.1 _) sum
  have ok (j) : place S η (B j) := by
    fin_cases j
    · exact p
    · exact q
    exact h.2.symm ▸ r
  have sub : active B ⊆ S := by
    intro v hv
    obtain ⟨j,hj⟩ := (mem_filter.mp hv).2
    exact by_contra fun out ↦ hj ((ok j).1 v out)
  refine ⟨(card_le_card sub).trans bound,fun v ↦ ?_,fun j ↦ ⟨?_,fun two ↦ ?_⟩⟩
  · unfold orientation
    split <;> simp
  · exact fun i hi ↦ by_contra fun ne ↦ hi (mem_filter.mpr ⟨mem_univ _,j,ne⟩)
  have nonempty : (active B).Nonempty := by
    by_contra empty
    have z (i) : B j i = 0 :=
      by_contra fun ne ↦ empty ⟨i,mem_filter.mpr ⟨mem_univ _,j,ne⟩⟩
    simp [mass,z] at two
  let a := (active B).min' nonempty
  have rel := normalize h sg ok (min'_mem _ nonempty) (fun b hb ↦ min'_le _ b hb)
  calc
    _ = η a * (η ⬝ᵥ B j) := by
      rw [dotProduct,dotProduct,mul_sum]
      refine sum_congr rfl fun i _ ↦ ?_
      by_cases e : B j i = 0
      · simp [e]
      rw [rel i (mem_filter.mpr ⟨mem_univ _,j,e⟩),mul_assoc]
    _ = 0 := by rw [(ok j).2 two,mul_zero]

theorem complete : Complete := by
  intro t B h v hv w hw ne
  obtain ⟨j,a,b⟩ := shared h v hv w hw
  obtain ⟨_,sg,ok⟩ := assign h
  exact ⟨j,pair (h.1 j) sg (ok j) ne a b⟩

end GroupOptimization.GeneralDeltaIP.Terminals
