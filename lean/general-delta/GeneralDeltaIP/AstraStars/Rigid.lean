import GeneralDeltaIP.AstraStars.Profiles

/-! # Disagreement sets are unions of nonempty profile classes

On an arm the two endpoint bits are distinguished by subtraction. For
equal signs we use that two rows with the same nonempty profile are
comparable. Mixed signs give two independent equations.
-/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Astra.Stars

open Module ForestLift ForestCode Function
open scoped Classical

variable {V E : Type} {T : ForestLift.Tree V} {C : ForestLift.Charts T E}
    {S : Set V} {x y z u v t s : V} {d : ℕ}


private theorem sign_cases {a b : ℚ} (ha : polarity a) (hb : polarity b) :
    a = b ∨ a = -b := by
  rcases ha with rfl|rfl <;> rcases hb with rfl|rfl <;> norm_num

private theorem signed_mul {a b : ℚ} (ha : polarity a) (hb : polarity b) :
    polarity (a*b) := by
  rcases ha with rfl|rfl <;> rcases hb with rfl|rfl <;> norm_num [polarity]

def changes (a : View → ℚ) (R : View → Prop) := ∃ i, R i ∧ ∃ j, R j ∧ a i ≠ a j

/-- The first endpoint is present at t, the second has bit y. The
comparison row has bits u,v, possibly both zero for a blank profile. -/
private theorem rigid {a b : View → ℚ} {R : View → Prop} {y u v : ℚ}
    (sa : ∀ i, polarity (a i)) (sb : ∀ i, polarity (b i))
    (missing : (∀ i, R i) ∨ a = b) (change : changes a R)
    (off : opposite R a b → y = 0) (uv : u = 0 ∨ u = 1) (vv : v = 0 ∨ v = 1)
    (mono : 1 ≤ u ∨ v ≤ y)
    (eq : ∀ i, R i → ∀ j, R j →
      (a i - a j) * (1-u) + (b i - b j) * (y-v) = 0) :
    u = 1 ∧ (opposite R a b → v = 0) := by
  obtain ⟨i,hi,j,hj,ne⟩ := change
  have e := eq i hi j hj
  have nz := sub_ne_zero.mpr ne
  by_cases opp : opposite R a b
  · rw [opp.2 i,opp.2 j,off opp] at e
    have val : 1-u + v = 0 := by
      apply (mul_eq_zero.mp (show (a i - a j) * (1-u+v) = 0 by linear_combination e)).resolve_left nz
    rcases uv with rfl|rfl <;> rcases vv with rfl|rfl <;> norm_num at val
    norm_num
  refine ⟨?_,fun h ↦ (opp h).elim⟩
  by_cases same : a = b
  · subst b
    rw [← mul_add] at e
    have val := (mul_eq_zero.mp e).resolve_left nz
    rcases uv with rfl|rfl
    · rcases mono with h|h <;> linarith
    rfl
  have all := missing.resolve_right same
  obtain ⟨r,hr⟩ : ∃ r, b r = a r := by
    by_contra! no
    exact opp ⟨all,fun l ↦ (sign_cases (sb l) (sa l)).resolve_left (no l)⟩
  obtain ⟨s,hs⟩ : ∃ s, b s = -a s := by
    by_contra! no
    exact same (funext fun l ↦ ((sign_cases (sb l) (sa l)).resolve_right (no l)).symm)
  have alt : u = 1 ∨ y = v := by
    have h := eq r (all r) s (all s)
    rw [hr,hs] at h
    rcases sa r with p|p <;> rcases sa s with q|q <;> rw [p,q] at h <;>
      (first | left; linarith only [h] | right; linarith only [h])
  rcases alt with h|h
  · exact h
  rw [h,sub_self,mul_zero,add_zero] at e
  exact (sub_eq_zero.mp ((mul_eq_zero.mp e).resolve_left nz)).symm

def patch (T : ForestLift.Tree V) (A : View → V → ℚ) (R : View → Prop)
    (x y : V) (a b : View → ℚ) :=
  {t | t ∈ T.P x ∧ (opposite R a b → t ∉ T.P y) ∧ t ∈ disagree A a R}

def UnitOn (T : ForestLift.Tree V) (A : View → V → ℚ) (S Z : Set V) : Prop :=
  ∀ t ∈ Z, (traceAt T S t).Nonempty ∧
    ∀ s, traceAt T S t = traceAt T S s → (∀ i, A i t = A i s) → s ∈ Z

private theorem patch_unit {A : View → V → ℚ} {R : View → Prop} {a b : View → ℚ}
    (sign : ∀ i t, polarity (A i t)) (sa : ∀ i, polarity (a i)) (sb : ∀ i, polarity (b i))
    (miss : (∀ i, R i) ∨ a = b)
    (equal : ∀ t s, traceAt T S t = traceAt T S s → (∀ i, A i t = A i s) →
      ∀ i, R i → ∀ j, R j →
        (column T (A i) x y (a i) (b i) - column T (A j) x y (a j) (b j)) t =
        (column T (A i) x y (a i) (b i) - column T (A j) x y (a j) (b j)) s)
    (blank : ∀ t, traceAt T S t = ∅ → ∀ i, R i → ∀ j, R j →
        (column T (A i) x y (a i) (b i) - column T (A j) x y (a j) (b j)) t = 0) :
    UnitOn T A S (patch T A R x y a b) := by
  rintro t ⟨left,right,dis⟩
  let a' i := A i t * a i
  let b' i := A i t * b i
  have m : (∀ i, R i) ∨ a' = b' := miss.imp_right fun h ↦ by simp [a',b',h]
  have flip : opposite R a' b' ↔ opposite R a b := by
    have nz i : A i t ≠ 0 := by rcases sign i t with h|h <;> norm_num [h]
    simp only [opposite,a',b',← mul_neg,mul_right_inj' (nz _)]
  have off (h : opposite R a' b') : mark (T.P y) t = 0 :=
    ite_eq_right (right (flip.mp h))
  have key := @rigid a' b' R (mark (T.P y) t)
  have sa' i := signed_mul (sign i t) (sa i)
  have sb' i := signed_mul (sign i t) (sb i)
  have one : mark (T.P x) t = 1 := ite_eq_left left
  have ne : (traceAt T S t).Nonempty := by
    by_contra no
    have bad := (@key 0 0 sa' sb' m dis off (.inl rfl) (.inl rfl) (.inr (by
      unfold mark; split <;> norm_num)) (by
        intro i hi j hj
        have h := blank t (Set.not_nonempty_iff_eq_empty.mp no) i hi j hj
        simp only [column,term,Pi.sub_apply,Pi.add_apply,one] at h
        unfold a' b'
        linear_combination h)).1
    exact zero_ne_one bad
  refine ⟨ne,?_⟩
  intro s eq sig
  have mv (w : V) : mark (T.P w) s = 0 ∨ mark (T.P w) s = 1 := by
    unfold mark
    split <;> simp
  have comp : 1 ≤ mark (T.P x) s ∨ mark (T.P y) s ≤ mark (T.P y) t := by
    obtain ⟨w,hw⟩ := ne
    have sw : s ∈ T.P w := (show w ∈ traceAt T S s from eq ▸ hw).2
    rcases le_total (T.ht s) (T.ht t) with le|le
    · left
      exact le_of_eq (ite_eq_left (T.nested left (T.chain sw hw.2 le))).symm
    right
    by_cases sy : s ∈ T.P y
    · simp [mark,sy,T.nested sy (T.chain hw.2 sw le)]
    unfold mark
    rw [ite_eq_right sy]
    split <;> norm_num
  obtain ⟨yes,no⟩ := @key _ _ sa' sb' m dis off (mv x) (mv y) comp (by
    intro i hi j hj
    have h := equal t s eq sig i hi j hj
    simp only [column,term,Pi.sub_apply,Pi.add_apply,one,← sig] at h
    unfold a' b'
    linear_combination h)
  refine ⟨by simpa [mark] using yes,fun h ↦ ?_,?_⟩
  · simpa [mark] using no (flip.mpr h)
  obtain ⟨i,hi,j,hj,diff⟩ := dis
  exact ⟨i,hi,j,hj,by rwa [← sig,← sig]⟩

theorem slice_limits (samples : Samples C S) (e : E) (t : V)
    (h : slice T C.A (C.R e) (C.u e) (C.v e) (C.a e) (C.b e) t) :
    ∃ Z, UnitOn T C.A S Z ∧ limits T Z t := by
  have equal (u v) (eq : traceAt T S u = traceAt T S v) (sig : ∀ i, C.A i u = C.A i v)
      (i) (hi : C.R e i) (j) (hj : C.R e j) :=
    show (column T (C.A i) (C.u e) (C.v e) (C.a e i) (C.b e i) -
      column T (C.A j) (C.u e) (C.v e) (C.a e j) (C.b e j)) u =
      (column T (C.A i) (C.u e) (C.v e) (C.a e i) (C.b e i) -
      column T (C.A j) (C.u e) (C.v e) (C.a e j) (C.b e j)) v by
        simpa only [Charts.gap,delta,ite_eq_left (And.intro hi hj)]
          using samples.equal u v eq sig i j e
  have blank (u) (eq : traceAt T S u = ∅)
      (i) (hi : C.R e i) (j) (hj : C.R e j) :=
    show (column T (C.A i) (C.u e) (C.v e) (C.a e i) (C.b e i) -
      column T (C.A j) (C.u e) (C.v e) (C.a e j) (C.b e j)) u = 0 by
        simpa only [Charts.gap,delta,ite_eq_left (And.intro hi hj)]
          using samples.blank u eq i j e
  have xl := patch_unit C.signed (C.left e) (C.right e) (C.missing e) equal blank
  have xr : UnitOn T C.A S (patch T C.A (C.R e) (C.v e) (C.u e) (C.b e) (C.a e)) := by
    apply patch_unit C.signed (C.right e) (C.left e) ((C.missing e).imp_right Eq.symm)
    · intro u v eq sig i hi j hj
      simpa only [column,add_comm] using equal u v eq sig i hi j hj
    intro u eq i hi j hj
    simpa only [column,add_comm] using blank u eq i hi j hj
  have rev : opposite (C.R e) (C.b e) (C.a e) ↔ opposite (C.R e) (C.a e) (C.b e) :=
    and_congr_right fun _ ↦ forall_congr' fun i ↦ ⟨fun h ↦ by rw [h,neg_neg],fun h ↦ by rw [h,neg_neg]⟩
  unfold slice at h
  split at h
  · rename_i opp
    have swap : disagree C.A (C.b e) (C.R e) = disagree C.A (C.a e) (C.R e) := by
      ext u
      simp only [disagree,Set.mem_ofPred_eq,opp.2,mul_neg,ne_eq,neg_inj]
    rcases h with h|h
    · refine ⟨_,xl,?_⟩
      simpa only [patch,opp,true_implies,Tree.arm,Set.ofPred_and,Set.ofPred_mem_eq,
        Set.sdiff_eq,Set.inter_assoc] using! h
    refine ⟨_,xr,?_⟩
    simpa only [patch,rev,opp,true_implies,Tree.arm,Set.ofPred_and,Set.ofPred_mem_eq,
      Set.sdiff_eq,Set.inter_assoc,swap] using! h
  rename_i opp
  rcases h with h|h
  · refine ⟨_,xl,?_⟩
    simpa [patch,opp,Set.ofPred_and] using! h
  refine ⟨_,xr,?_⟩
  simpa [patch,rev,opp,Set.ofPred_and] using! h
end GroupOptimization.GeneralDeltaIP.Astra.Stars
