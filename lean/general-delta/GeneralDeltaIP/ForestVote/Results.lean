import GeneralDeltaChallenges.ForestVote

/-! # Factoring the majority sign on a piece with a common reference -/

namespace GroupOptimization.GeneralDeltaIP.ForestLift

private theorem product {x y : ℚ} (hx : polarity x) (hy : polarity y) : polarity (x*y) := by
  rcases hx with rfl|rfl <;> rcases hy with rfl|rfl <;> norm_num [polarity]

private theorem sign_vote (a : View → ℚ) (ha : ∀ i, polarity (a i)) : polarity (vote a) := by
  unfold vote
  rcases ha 0 with h|h <;> rcases ha 1 with k|k <;> rcases ha 2 with l|l <;>
    norm_num [polarity,h,k,l]

private theorem scale (a : View → ℚ) {x : ℚ} (hx : polarity x) :
    vote (fun i ↦ a i * x) = vote a * x := by
  rcases hx with rfl|rfl <;> unfold vote <;> ring

private theorem majority {R : View → Prop} (hr : many R) (a : View → ℚ)
    {x : ℚ} (hx : polarity x) (eq : ∀ i, R i → a i = x) : vote a = x := by
  unfold vote
  rcases hr with ⟨h,k⟩|⟨h,k⟩|⟨h,k⟩ <;> rw [eq _ h,eq _ k] <;>
    rcases hx with rfl|rfl <;> ring

theorem voteWorks : Vote := by
  intro V A f signs
  have row (t : V) : polarity (chooseRow A f t) :=
    sign_vote _ fun i ↦ product (signs i t) (signs i (f t))
  refine ⟨row,?_⟩
  intro b R S hb hr constant clear views
  rcases S.eq_empty_or_nonempty with rfl|⟨s,hs⟩
  · exact ⟨1,Or.inl rfl,fun _ _ _ h ↦ h.elim⟩
  have agree (i) (hi : R i) (j) (hj : R j) (t) (ht : t ∈ S) : A i t * b i = A j t * b j :=
    by_contra fun ne ↦ Set.disjoint_left.mp clear ht ⟨i,hi,j,hj,ne⟩
  let B (i : View) := A i (f s) * b i
  have hB (i) : polarity (B i) := product (signs i _) (hb i)
  refine ⟨vote B,sign_vote B hB,?_⟩
  intro i hi t ht
  let a (j : View) := A j t * A j (f t)
  let x := A i t * b i
  have hx : polarity x := product (signs i _) (hb i)
  have onView (j) (hj : R j) : a j * x = B j := by
    unfold a x B
    rw [agree i hi j hj t ht,constant t ht s hs]
    rcases signs j t with h|h <;> rw [h] <;> ring
  have eq : vote (fun j ↦ a j * x) = vote B := by
    rcases views with all|closed
    · exact congrArg vote (funext fun j ↦ onView j (all j))
    have same (j) (hj : R j) : B j = B i := agree j hj i hi _ (closed s hs)
    exact (majority hr _ (hB i) (fun j hj ↦ (onView j hj).trans (same j hj))).trans
      (majority hr B (hB i) same).symm
  rw [scale a hx] at eq
  change vote a * vote B = x
  rw [← eq]
  have ha : polarity (vote a) := row t
  rcases ha with h|h <;> rw [h] <;> ring

end GroupOptimization.GeneralDeltaIP.ForestLift
