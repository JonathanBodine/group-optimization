import GeneralDeltaChallenges.TrioPath
import GeneralDeltaIP.PortAllowed.Results

/-! The middle endpoint is the first vertex shared by the two nonzero rows.
A zero row imposes no condition. If no vertex qualifies, the middle is ground. -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Terminals

open Finset Matrix Stable.Clause Gain.Reading
open scoped Classical

variable {n t : ℕ} {B : Trio t}

namespace PathProof

open GroupOptimization.GeneralDeltaIP.Flow PortLinks

def candidate (B : Trio t) (v : Fin t) :=
  (B 0 v ≠ 0 ∨ B 1 v ≠ 0) ∧
    ∀ w, (B 0 w ≠ 0 → B 0 v ≠ 0) ∧ (B 1 w ≠ 0 → B 1 v ≠ 0)

def chosen (B : Trio t) (v : Fin t) :=
  candidate B v ∧ ∀ w, candidate B w → v ≤ w

def middle (B : Trio t) (v : Fin t) : ℤ :=
  if chosen B v then if B 0 v = 0 then B 1 v else -B 0 v else 0

def positions (B : Trio t) : Trio t :=
  Matrix.of ![B 0 + middle B, middle B, middle B - B 1]

private theorem third {z : Fin t → ℤ} (s : Simple z) {v w : Fin t}
    (ne : v ≠ w) (x : z v ≠ 0) (y : z w ≠ 0) {u : Fin t} (a : u ≠ v) (b : u ≠ w) :
    z u = 0 := by
  have h : ∑ j ∈ ({u,v,w} : Finset _), |z j| ≤ mass z :=
    sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ ↦ abs_nonneg _)
  have sm := (ternary s).1
  simp [a,b,ne,abs_eq_max_neg] at h
  omega

private theorem force {x y z : Fin t → ℤ} (sx : Simple x) (sz : Simple z)
    (sum : z = x + y) {v w : Fin t} (ne : v ≠ w) (a : x v ≠ 0) (b : x w ≠ 0) :
    ∃ u, x u ≠ 0 ∧ ∀ l, y l ≠ 0 → y u ≠ 0 := by
  by_cases hv : y v ≠ 0
  · exact ⟨v,a,fun _ _ ↦ hv⟩
  by_cases hw : y w ≠ 0
  · exact ⟨w,b,fun _ _ ↦ hw⟩
  simp only [not_not] at hv hw
  refine ⟨v,a,fun l nz ↦ False.elim ?_⟩
  have lv : l ≠ v := fun e ↦ nz (e.symm ▸ hv)
  have lw : l ≠ w := fun e ↦ nz (e.symm ▸ hw)
  have c := third sx ne a b lv lw
  have d := third sz ne (by simpa [sum,hv]) (by simpa [sum,hw]) lv lw
  exact nz (by simpa [sum,c] using d)

private theorem least {u : Fin t} (hu : candidate B u) : ∃ i, chosen B i := by
  let S := univ.filter (candidate B)
  have h : S.Nonempty := ⟨u,mem_filter.mpr ⟨mem_univ _,hu⟩⟩
  exact ⟨S.min' h,(mem_filter.mp (S.min'_mem h)).2,
    fun w hw ↦ S.min'_le _ (mem_filter.mpr ⟨mem_univ _,hw⟩)⟩

private theorem middle_unique {v w : Fin t} (x : middle B v ≠ 0) (y : middle B w ≠ 0) :
    v = w := by
  have hit (i) (h : middle B i ≠ 0) : chosen B i := by
    by_contra e
    simp [middle,e] at h
  exact le_antisymm ((hit v x).2 w (hit w y).1) ((hit w y).2 v (hit v x).1)

private theorem sign (h : Legal B) (v : Fin t) :
    |middle B v| ≤ 1 ∧
    (chosen B v → B 0 v ≠ 0 → middle B v = -B 0 v) ∧
    (chosen B v → B 1 v ≠ 0 → middle B v = B 1 v) := by
  have x := abs_le.mp ((ternary (h.1 0)).2 v)
  have y := abs_le.mp ((ternary (h.1 1)).2 v)
  have z := abs_le.mp ((ternary (h.1 2)).2 v)
  have e : B 2 v = B 0 v + B 1 v := congrFun h.2 v
  unfold middle
  rw [abs_le]
  by_cases c : chosen B v
  · simp only [c,ite_true,true_implies]
    split <;> omega
  simp [c]

private theorem simple_pos (h : Legal B) (i : Fin 3) :
    (∀ v, |positions B i v| ≤ 1) ∧
    (∀ v w, positions B i v ≠ 0 → positions B i w ≠ 0 → v = w) := by
  have left (v) : B 0 v ≠ 0 → B 0 v + middle B v ≠ 0 → ¬ chosen B v := by
    intro a b c
    exact b (by rw [(sign h v).2.1 c a,add_neg_cancel])
  have right (v) : B 1 v ≠ 0 → middle B v - B 1 v ≠ 0 → ¬ chosen B v := by
    intro a b c
    exact b (sub_eq_zero.mpr ((sign h v).2.2 c a))
  fin_cases i
  · change (∀ v, |B 0 v + middle B v| ≤ 1) ∧
      (∀ v w, B 0 v + middle B v ≠ 0 → B 0 w + middle B w ≠ 0 → v = w)
    by_cases zero : ∀ v, B 0 v = 0
    · simp only [zero,zero_add]
      exact ⟨fun v ↦ (sign h v).1,fun _ _ ↦ middle_unique⟩
    obtain ⟨l,hl⟩ := not_forall.mp zero
    have hit (v) (x : B 0 v + middle B v ≠ 0) : B 0 v ≠ 0 := by
      by_cases hv : chosen B v
      · exact (hv.1.2 l).1 hl
      simpa [middle,hv] using x
    constructor
    · intro v
      by_cases z : B 0 v + middle B v = 0
      · simp [z]
      simpa [middle,left v (hit v z) z] using (ternary (h.1 0)).2 v
    intro v w a b
    by_contra ne
    obtain ⟨u,x,y⟩ := force (h.1 0) (h.1 2) h.2 ne (hit v a) (hit w b)
    obtain ⟨j,hj⟩ := least (B := B) (u := u) ⟨.inl x,fun k ↦ ⟨fun _ ↦ x,y k⟩⟩
    exact (hj.1.2 l).1 hl (third (h.1 0) ne (hit v a) (hit w b)
      (fun eq ↦ left v (hit v a) a (eq ▸ hj)) (fun eq ↦ left w (hit w b) b (eq ▸ hj)))
  · exact ⟨fun v ↦ (sign h v).1,fun _ _ ↦ middle_unique⟩
  change (∀ v, |middle B v - B 1 v| ≤ 1) ∧
    (∀ v w, middle B v - B 1 v ≠ 0 → middle B w - B 1 w ≠ 0 → v = w)
  by_cases zero : ∀ v, B 1 v = 0
  · simp only [zero,sub_zero]
    exact ⟨fun v ↦ (sign h v).1,fun _ _ ↦ middle_unique⟩
  obtain ⟨l,hl⟩ := not_forall.mp zero
  have hit (v) (x : middle B v - B 1 v ≠ 0) : B 1 v ≠ 0 := by
    by_cases hv : chosen B v
    · exact (hv.1.2 l).2 hl
    simpa [middle,hv] using x
  constructor
  · intro v
    by_cases z : middle B v - B 1 v = 0
    · simp [z]
    simpa [middle,right v (hit v z) z] using (ternary (h.1 1)).2 v
  intro v w a b
  by_contra ne
  obtain ⟨u,x,y⟩ := force (h.1 1) (h.1 2) (h.2.trans (add_comm _ _)) ne (hit v a) (hit w b)
  obtain ⟨j,hj⟩ := least (B := B) (u := u) ⟨.inr x,fun k ↦ ⟨y k,fun _ ↦ x⟩⟩
  exact (hj.1.2 l).2 hl (third (h.1 1) ne (hit v a) (hit w b)
    (fun eq ↦ right v (hit v a) a (eq ▸ hj)) (fun eq ↦ right w (hit w b) b (eq ▸ hj)))

theorem endpoint (h : Legal B) (i : Fin 3) : ∃ p, pin p = positions B i := by
  obtain ⟨small,unique⟩ := simple_pos h i
  by_cases z : ∀ v, positions B i v = 0
  · exact ⟨none,(funext z).symm⟩
  obtain ⟨v,hv⟩ := not_forall.mp z
  refine ⟨some (v,decide (positions B i v = 1)),?_⟩
  funext w
  by_cases e : w = v
  · subst w
    have a := abs_le.mp (small v)
    simp [pin,unit,Stable.Box.act]
    split <;> omega
  have hw : positions B i w = 0 := by_contra fun nw ↦ e (unique w v nw hv)
  simp [pin,unit,e,hw]

end PathProof
end GroupOptimization.GeneralDeltaIP.Terminals
