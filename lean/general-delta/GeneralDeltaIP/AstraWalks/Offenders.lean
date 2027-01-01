import GeneralDeltaChallenges.AstraWalksOrderly
import GeneralDeltaIP.AstraWalks.Witnesses

/-! # Repeated vertices and offending pairs yield witnesses -/

noncomputable section
namespace GroupOptimization.GeneralDeltaIP.AstraWalks.Trails
open GeneralDeltaIP.Flow Finset
open scoped Classical

variable {V I U E : Type} {f : I → Dart V} {g : E → Dart U} {a b q : ℕ}


theorem interval_span (i j : ℕ) : Interval (spanAt i j) := interval_Icc _ _

theorem in_span (i j : ℕ) : i ∈ spanAt i j ∧ j ∈ spanAt i j :=
  ⟨mem_Icc.mpr ⟨min_le_left ..,le_max_left ..⟩,mem_Icc.mpr ⟨min_le_right ..,le_max_right ..⟩⟩

theorem Interval.span {A : Finset ℕ} (a : Interval A) {i j} (u : i ∈ A) (v : j ∈ A) :
    spanAt i j ⊆ A := by
  rcases le_total i j with h|h
  · simpa only [spanAt,min_eq_left h,max_eq_right h] using a.encloses u v
  simpa only [spanAt,min_eq_right h,max_eq_left h] using a.encloses v u

theorem icc_small {i j n : ℕ} (h : j < n) : Icc i j ⊆ range n :=
  fun _ u ↦ mem_range.mpr ((mem_Icc.mp u).2.trans_lt h)

namespace Tour

variable {S : Finset I} {T : Tour f S} {i j k l : ℕ}

theorem Contact.flip (h : T.Contact i j) : T.Contact j i := Eq.symm h

theorem Contact.compare (h : T.Contact i j) : T.x i = T.x j ∨ T.x i = mate (T.x j) := by
  by_cases e : (T.x i).2 = (T.x j).2
  · exact .inl (Prod.ext h e)
  refine .inr (Prod.ext h ?_)
  change (T.x i).2 = !(T.x j).2
  cases u : (T.x i).2 <;> cases v : (T.x j).2 <;> simp_all

theorem mate_color (σ : V → Bool) (x : State V) : recolor σ (mate x) ≠ recolor σ x := by
  unfold recolor mate
  cases x.2 <;> cases σ x.1 <;> simp

theorem repetition (h : T.Contact i j) (lt : i < j) (u : j < S.card) : T.Witness (Icc i j) := by
  refine ⟨icc_small u,⟨fun _ ↦ Icc i j,fun _ ↦ interval_Icc _ _,by simp⟩,
    T.slab i j,T.slab_le Subset.rfl,?_⟩
  rcases h.compare with e|e
  · exact .inl ⟨T.slab_ne lt,by rw [T.telescope lt.le u.le,e,sub_self]⟩
  right
  rintro ⟨σ,ok⟩
  have eq := implies_direct ok lt.le u.le (Subset.refl (T.slab i j))
  rw [e] at eq
  exact mate_color _ _ eq

private theorem forced {σ : V → Bool}
    (a : T.Contact i k) (b : T.Contact j l)
    (eq : recolor σ (T.x i) = recolor σ (T.x j))
    (eq' : recolor σ (T.x k) = recolor σ (T.x l)) :
    T.x i = T.x k ∧ T.x j = T.x l ∨ T.x i = mate (T.x k) ∧ T.x j = mate (T.x l) := by
  rcases a.compare with p|p <;> rcases b.compare with q|q
  · exact .inl ⟨p,q⟩
  · rw [p,q,eq'] at eq
    exact (mate_color _ _ eq.symm).elim
  · rw [p,q,← eq'] at eq
    exact (mate_color _ _ eq).elim
  exact .inr ⟨p,q⟩

theorem offendingWitness : OffendingWitness := by
  intro V I f S T i j k l jn kn ln dis bad
  obtain ⟨lt,ne,a,b,no⟩ := bad
  have hi : max k l < S.card := max_lt kn ln
  have lo : min k l < max k l := by omega
  let W := T.slab i j ∪ T.slab (min k l) (max k l)
  refine ⟨union_subset (icc_small jn) (icc_small hi),
    ⟨fun r ↦ if r then spanAt k l else Icc i j,fun r ↦ by cases r <;> exact interval_Icc _ _,rfl⟩,
    W,union_subset (T.slab_le subset_union_left) (T.slab_le subset_union_right),?_⟩
  have d := (T.inner_disjoint (icc_small jn) (icc_small hi) dis).mono
    (T.slab_le Subset.rfl) (T.slab_le Subset.rfl)
  by_cases neg : Negative f W
  · exact .inr neg
  obtain ⟨σ,ok⟩ := not_not.mp neg
  have e := implies_direct (T := T) ok lt.le jn.le subset_union_left
  have u := implies_direct (T := T) ok lo.le hi.le subset_union_right
  have ek : recolor σ (T.x k) = recolor σ (T.x l) := by
    rcases le_total k l with t|t
    · simpa [min_eq_left t,max_eq_right t] using u
    simpa [min_eq_right t,max_eq_left t] using u.symm
  left
  apply T.linked lt lo jn.le hi.le d
  rcases forced a b e ek with ⟨p,q⟩|⟨p,q⟩
  · have t : l < k := lt_of_le_of_ne (le_of_not_gt fun h ↦ no (.inl ⟨p,q,h⟩)) ne.symm
    exact .inl (by rw [min_eq_right t.le,max_eq_left t.le]; exact ⟨p,q⟩)
  have t : k < l := lt_of_le_of_ne (le_of_not_gt fun h ↦ no (.inr ⟨p,q,h⟩)) ne
  exact .inr (by rw [min_eq_left t.le,max_eq_right t.le]; exact ⟨p,q⟩)

end Tour
end GroupOptimization.GeneralDeltaIP.AstraWalks.Trails
