import GeneralDeltaChallenges.RailReadWeights
import GeneralDeltaIP.RailOrderStrips.Results

/-! # Reading and fitting a centered board group by group -/

namespace GroupOptimization.GeneralDeltaIP.RailRead

open Relations SquareTest Records RailPlan RailOrder Finset

variable {M R W : Type} [Fintype M] {p k : ℕ} {D L : M → Bits R}
    {u : Plan R M W k} {out : Bits W → Bits (Fin 3)}

private theorem agreement (solves : Solves D L u out) (x : Bits (Bundle p M))
    (i : Fin p) (a : Fin k) :
    weight D L x i (u.start a) = weight D L x i (u.stop a) ↔
    signal D L (fun b ↦ x (i,b)) (u.start a) = signal D L (fun b ↦ x (i,b)) (u.stop a) := by
  rw [← sub_eq_zero, weight, weight, ← sum_sub_distrib,
    sum_eq_single_of_mem i (mem_univ _)]
  · simp [signal,sub_eq_zero]
  · intro j _ ne
    simp [ne, solves.stable a]

theorem groupFitResult : GroupFit := by
  intro M R W _ p k D L u out solves x
  constructor
  · rintro ⟨off,matchAt⟩
    have localFit (i : Fin p) : fits D L u (fun b ↦ x (i,b)) :=
      ⟨fun b hb ↦ off (i,b) hb, fun a ↦ (agreement solves x i a).mp (matchAt (i,a))⟩
    refine ⟨fun i w ↦ x (i,u.keep w), ?_⟩
    funext ⟨i,b⟩
    exact congrFun (solves.unique _ (localFit i)) b
  · rintro ⟨z,rfl⟩
    refine ⟨fun i hi ↦ (solves.includes (z i.1)).1 i.2 hi, ?_⟩
    rintro ⟨i,a⟩
    exact (agreement solves _ i a).mpr ((solves.includes (z i)).2 a)

theorem groupRead : GroupRead := by
  intro M R W _ p k D L u out solves z i later a
  rw [weight, sum_eq_single_of_mem i (mem_univ _)]
  · simpa [signal, encode] using solves.labels (z i) a
  intro j _ ne
  rcases ne.lt_or_gt with lt | gt
  · simp [lt]
  · simp [encode, later j gt, solves.zero]

private theorem within {i : Fin p} {a b : Fin 4} (lt : a < b) : item i a < item i b := by
  rw [Fin.lt_def]
  simpa [item,finProdFinEquiv] using lt

theorem fold : Fold := by
  intro J R M _ n p P r v D L data x i a
  rw [SquareTest.transpose, Fintype.sum_prod_type, weight]
  apply sum_congr rfl
  intro j _
  apply sum_congr rfl
  rintro ⟨b,y⟩ _
  apply congrArg (x (j,b,y) * ·)
  rcases a with ⟨c,z⟩
  change block P r v (item j b) (item i c) y z =
    if j < i then 0 else if j = i then entry D L (b,y) (c,z) else L y z
  rcases lt_trichotomy j i with lt | rfl | gt
  · rw [ite_eq_left lt,(data.2 _ _ (lt_item lt b c)).1]
    rfl
  · simp only [lt_self_iff_false, ↓reduceIte,entry]
    rcases lt_trichotomy b c with lt | rfl | gt
    · rw [ite_eq_left lt,(data.2 _ _ (within lt)).1]
      rfl
    · simp [data.1]
    · rw [ite_eq_right gt.not_gt,ite_eq_right gt.ne',(data.2 _ _ (within gt)).2]
  · rw [ite_eq_right gt.not_gt,ite_eq_right gt.ne',(data.2 _ _ (lt_item gt c b)).2]

end GroupOptimization.GeneralDeltaIP.RailRead
