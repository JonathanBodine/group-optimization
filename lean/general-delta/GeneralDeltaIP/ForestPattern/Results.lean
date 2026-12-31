import GeneralDeltaChallenges.ForestPattern

/-! # Recovering forest path marks from differences between charts -/

namespace GroupOptimization.GeneralDeltaIP.ForestLift

open scoped Classical

variable {V : Type} {T : Tree V} {A : View → V → ℚ} {R : View → Prop}
    {b₁ b₂ : View → ℚ} {x y u v : V}

private theorem balance (h : unchanged T A R b₁ b₂ x y u v)
    {i j : View} (hi : R i) (hj : R j) (t : V) :
    (A i t * b₁ i - A j t * b₁ j) * (mark (T.P x) t - mark (T.P u) t) +
    (A i t * b₂ i - A j t * b₂ j) * (mark (T.P y) t - mark (T.P v) t) = 0 := by
  have eq := congrFun (h i hi j hj) t
  simp only [column,term,Pi.sub_apply,Pi.add_apply] at eq
  linear_combination eq

private theorem signs {a b : ℚ} (ha : polarity a) (hb : polarity b) :
    a = b ∨ a = -b := by
  rcases ha with rfl|rfl <;> rcases hb with rfl|rfl <;> norm_num

private theorem product {a b : ℚ} (ha : polarity a) (hb : polarity b) :
    polarity (a*b) := by
  rcases ha with rfl|rfl <;> rcases hb with rfl|rfl <;> norm_num [polarity]

theorem mixed : Mixed := by
  intro V T A R b₁ b₂ x y u v ha hb hc all opp ne h
  obtain ⟨r,hr⟩ : ∃ r, b₂ r = b₁ r := by
    by_contra! no
    exact opp ⟨all,fun i ↦ (signs (hc i) (hb i)).resolve_left (no i)⟩
  obtain ⟨s,hs⟩ : ∃ s, b₂ s = -b₁ s := by
    by_contra! no
    exact ne (funext fun i ↦ ((signs (hc i) (hb i)).resolve_right (no i)).symm)
  ext t
  rw [Set.mem_inter_iff,Set.mem_inter_iff]
  refine and_congr_left fun ht ↦ ?_
  obtain ⟨i,hi,j,hj,diff⟩ := ht
  have eq : mark (T.P x) t = mark (T.P u) t := by
    have e := balance h (all r) (all s) t
    rw [hr,hs,mul_neg] at e
    have alt : mark (T.P x) t = mark (T.P u) t ∨ mark (T.P y) t = mark (T.P v) t := by
      rcases product (ha r t) (hb r) with p|p <;>
        rcases product (ha s t) (hb s) with q|q <;>
        rw [p,q] at e <;> (first | left; linarith only [e] | right; linarith only [e])
    rcases alt with hx|hy
    · exact hx
    have e' := balance h hi hj t
    rw [hy,sub_self,mul_zero,add_zero] at e'
    exact sub_eq_zero.mp ((mul_eq_zero.mp e').resolve_left (sub_ne_zero.mpr diff))
  by_cases hx : t ∈ T.P x <;> by_cases hu : t ∈ T.P u <;> simp [mark,hx,hu] at eq ⊢

private theorem proportional (h : unchanged T A R b₁ b₂ x y u v)
    (c : ℚ) (hc : ∀ i, b₂ i = b₁ i * c) (t : V) (ht : t ∈ disagree A b₁ R) :
    mark (T.P x) t + c * mark (T.P y) t = mark (T.P u) t + c * mark (T.P v) t := by
  obtain ⟨i,hi,j,hj,ne⟩ := ht
  have eq := balance h hi hj t
  rw [hc i,hc j] at eq
  apply mul_left_cancel₀ (sub_ne_zero.mpr ne)
  linear_combination eq

private theorem arm_eq {D : Set V} (eq : ∀ t ∈ D,
    mark (T.P x) t - mark (T.P y) t = mark (T.P u) t - mark (T.P v) t) :
    T.arm x y ∩ D = T.arm u v ∩ D := by
  have mem (a b t : V) : t ∈ T.arm a b ↔ mark (T.P a) t - mark (T.P b) t = 1 := by
    by_cases ha : t ∈ T.P a <;> by_cases hb : t ∈ T.P b <;>
      norm_num [Tree.arm,mark,ha,hb]
  ext t
  rw [Set.mem_inter_iff,Set.mem_inter_iff]
  exact and_congr_left fun ht ↦ by rw [mem,mem,eq t ht]

theorem transfer_of (pairs : Swap) : Transfer := by
  intro V T H A R b₁ b₂ x y u v ha hb hc views h clean
  unfold cleanColumn at clean ⊢
  by_cases opp : opposite R b₁ b₂
  · rw [ite_eq_left opp] at clean ⊢
    have eq (t) (ht : t ∈ disagree A b₁ R) :
        mark (T.P x) t - mark (T.P y) t = mark (T.P u) t - mark (T.P v) t := by
      simpa [sub_eq_add_neg] using proportional h (-1) (fun i ↦ by simp [opp.2 i]) t ht
    have rev (t) (ht : t ∈ disagree A b₁ R) :
        mark (T.P y) t - mark (T.P x) t = mark (T.P v) t - mark (T.P u) t := by
      simpa using congrArg Neg.neg (eq t ht)
    rw [arm_eq eq,arm_eq rev] at clean
    exact clean
  rw [ite_eq_right opp] at clean ⊢
  by_cases equal : b₁ = b₂
  · subst b₂
    rcases pairs T (disagree A b₁ R) x y u v
      (fun t ht ↦ by simpa using proportional h 1 (fun _ ↦ by simp) t ht) with
        ⟨left,right⟩ | ⟨left,right⟩
    · rw [← left,← right]
      exact clean
    rw [← left,← right]
    exact clean.symm
  have all := views.resolve_right equal
  have rev : unchanged T A R b₂ b₁ y x v u := by
    intro i hi j hj
    unfold column
    rw [add_comm,add_comm (term (A j) (T.P y) _),add_comm (term (A i) (T.P v) _),
      add_comm (term (A j) (T.P v) _)]
    exact h i hi j hj
  have no : ¬ opposite R b₂ b₁ := fun h' ↦ opp ⟨all,fun i ↦ by rw [h'.2 i,neg_neg]⟩
  rw [← mixed T A R b₁ b₂ x y u v ha hb hc all opp equal h,
      ← mixed T A R b₂ b₁ y x v u ha hc hb all no (Ne.symm equal) rev]
  exact clean

end GroupOptimization.GeneralDeltaIP.ForestLift
