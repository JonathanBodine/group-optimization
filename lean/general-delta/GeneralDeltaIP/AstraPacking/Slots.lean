import GeneralDeltaChallenges.AstraPackingSubtrees

/-! # The change of coordinates on disjoint triples -/
noncomputable section
namespace GroupOptimization.GeneralDeltaIP.AstraPacking.Joins
open Matrix Finset StarRefinement LaminarTrees Paper.S2.Assembly
open scoped Classical

variable {E I J : Type} [Fintype E] [Fintype I] [Fintype J]
  {n : ℕ} {o : Output} {s : Finset (Index o)}
variable {T : J → Triple E}

namespace Triple

def Separate (T : J → Triple E) := ∀ e : E, ∀ i j, (T i).has e → (T j).has e → i = j

def slot (T : J → Triple E) (e : E) : E × ℤ :=
  if h : ∃ j, (T j).has e then
    let t := T h.choose
    if e = t.a then (t.c,1) else if e = t.b then (t.b,-1) else (t.a,0)
  else (e,1)

def chi (T : J → Triple E) : Matrix J E ℤ :=
  Matrix.of fun j e ↦ if (T j).has e then 1 else 0

def lift (T : J → Triple E) (y : E → ℤ) (e : E) :=
  (slot T (slot T e).1).2 * y (slot T e).1

omit [Fintype E] in
theorem off (e : E) (h : ∀ j, ¬(T j).has e) : slot T e = (e,1) :=
  dite_eq_right (by simpa using h)

variable (h : Separate T) (j : J)

include h in
omit [Fintype E] in
theorem at_has (e : E) (m : (T j).has e) : slot T e =
    if e = (T j).a then ((T j).c,1) else if e = (T j).b then ((T j).b,-1) else ((T j).a,0) := by
  have v : ∃ i, (T i).has e := ⟨j,m⟩
  rw [slot,dite_eq_left v]
  simp only [h e _ _ v.choose_spec m]

include h in
omit [Fintype E] in
theorem at_a : slot T (T j).a = ((T j).c,1) := by
  rw [at_has h j _ (Or.inl rfl),ite_eq_left rfl]

include h in
omit [Fintype E] in
theorem at_b : slot T (T j).b = ((T j).b,-1) := by
  rw [at_has h j _ (Or.inr (Or.inl rfl)),ite_eq_right (T j).ab.symm,ite_eq_left rfl]

include h in
omit [Fintype E] in
theorem at_c : slot T (T j).c = ((T j).a,0) := by
  rw [at_has h j _ (Or.inr (Or.inr rfl)),ite_eq_right (T j).ac.symm,ite_eq_right (T j).bc.symm]

def turn (h : Separate T) : Equiv.Perm E where
  toFun e := (slot T e).1
  invFun e := (slot T e).1
  left_inv e := by
    by_cases m : ∃ j, (T j).has e
    · obtain ⟨j,rfl|rfl|rfl⟩ := m <;> simp [at_a h,at_b h,at_c h]
    simp [off e (not_exists.mp m)]
  right_inv e := by
    by_cases m : ∃ j, (T j).has e
    · obtain ⟨j,rfl|rfl|rfl⟩ := m <;> simp [at_a h,at_b h,at_c h]
    simp [off e (not_exists.mp m)]

omit [Fintype J] in
theorem chi_sum (T : J → Triple E) (j : J) (u : E → ℤ) :
    ∑ e, chi T j e * u e = u (T j).a + u (T j).b + u (T j).c := by
  have e : (univ.filter ((T j).has)) = {(T j).a,(T j).b,(T j).c} := by ext;simp [has]
  simp [chi,ite_mul,← sum_filter,e,(T j).ab,(T j).bc,(T j).ac,add_assoc]

omit [Fintype J] in
theorem chi_dot (T : J → Triple E) (j : J) (u : E → ℤ) :
    u ⬝ᵥ chi T j = u (T j).a + u (T j).b + u (T j).c := by
  rw [dotProduct_comm];exact chi_sum T j u

include h in
omit [Fintype E] in
theorem values (y : E → ℤ) :
    lift T y (T j).a = 0 ∧ lift T y (T j).b = -y (T j).b ∧ lift T y (T j).c = y (T j).a := by
  simp [lift,at_a h,at_b h,at_c h]

include h in
theorem copies {y : E → ℤ} (zero : chi T *ᵥ y = 0) : Copies T (lift T y) y := by
  refine ⟨fun j ↦ ?_,fun e he ↦ by simp [lift,off e he]⟩
  obtain ⟨a,b,c⟩ := values h j y
  have e : y (T j).a + y (T j).b + y (T j).c = 0 :=
    (chi_sum T j y).symm.trans (congrFun zero j)
  unfold cycle
  omega

end Triple
end GroupOptimization.GeneralDeltaIP.AstraPacking.Joins