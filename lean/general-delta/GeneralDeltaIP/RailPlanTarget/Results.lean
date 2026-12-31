import GeneralDeltaChallenges.RailPlanEqual

/-! # Selecting three ordered positions from the changes of the chain word -/

namespace GroupOptimization.GeneralDeltaIP.RailPlan

open Relations Records Function Finset

variable {n k : ℕ} {D L : Bits Arm} {g : Fin 4 → Fin 3 → Gap n}

private theorem jump (low : ∀ a, derivativeAt L a = 0) (i : Fin 4)
    (early : i.val ≤ k) (a : Fin 3) :
    word D L k (i,a,false) + word D L k (i,a,true) = derivativeAt D a := by
  unfold word signal
  rw [← sum_add_distrib, sum_eq_single_of_mem (i,()) (mem_univ _)]
  · simp [entry,early,derivativeAt]
  rintro ⟨j,⟨⟩⟩ _ ne
  have diff : j ≠ i := fun eq ↦ ne (by rw [eq])
  rw [← mul_add]
  by_cases lt : j < i
  · simp [entry,lt]
  · have zero : L (a,false) + L (a,true) = 0 := low a
    simp [entry,lt,diff,zero]

private theorem consistent (pos : Positions g D L) (i j : Fin 4) (a b : Arm)
    (eq : ends g i a = ends g j b) : word D L k (i,a) = word D L k (j,b) := by
  have same : i = j := by_contra fun ne ↦ pos.apart i j ne a b eq
  subst j
  obtain ⟨d,l⟩ := pos.consistent i a b eq
  unfold word signal
  apply sum_congr rfl
  intro t _
  simp [entry,d,l]

theorem targetOf (alt : Alternate) : Target := by
  intro n k T a q D L g pos high low
  let gap := fun i ↦ g (q.gap i).1 (q.gap i).2
  let t : Fin 3 → Bool → Spot Arm := fun i b ↦ ((q.gap i).1, (q.gap i).2, b)
  let r := fun i b ↦ word D L k (t i b)
  have inj : Injective gap := by
    intro i j eq
    have same : (q.gap i).1 = (q.gap j).1 := by_contra fun ne ↦
      pos.apart _ _ ne ((q.gap i).2,false) ((q.gap j).2,false)
        (congrArg (fun u ↦ tip u false) eq)
    apply q.distinct
    refine Prod.ext same (pos.rows (q.gap j).1 ?_)
    unfold gap at eq
    rwa [same] at eq
  have flip (i) : r i false ≠ r i true := by
    intro eq
    have sum : r i false + r i true = derivativeAt D (q.gap i).2 :=
      jump low _ (q.early i) _
    exact high _ (by rw [← sum,eq,CharTwo.add_self_eq_zero])
  obtain ⟨u,order,values⟩ := alt gap r inj flip (fun i j b c eq ↦
    consistent pos _ _ ((q.gap i).2,b) ((q.gap j).2,c) eq)
  exact ⟨fun i ↦ t (u i).1 (u i).2,order,fun i ↦ q.same (u i).1,values⟩

end GroupOptimization.GeneralDeltaIP.RailPlan
