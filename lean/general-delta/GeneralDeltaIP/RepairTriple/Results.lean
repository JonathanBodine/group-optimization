import GeneralDeltaChallenges.RepairThreePredictions
import GeneralDeltaIP.RepairThree.Results
import GeneralDeltaIP.RepairBasics.Results
import GeneralDeltaIP.RepairPredict.Results

/-! # Predicting all rows from a maximal triple of disjoint bases -/

namespace GroupOptimization.GeneralDeltaIP.PairRepair

open Relations Block Function Module
open scoped Classical

private theorem pickThree {I : Type} [Fintype I] (S : Fin 3 → Set I)
    (large : ∀ i, 2 < (S i).ncard) :
    ∃ e : Fin 3 → I, Injective e ∧ ∀ i, e i ∈ S i := by
  have pick (i) (T : Set I) (small : T.ncard ≤ 2) : ∃ a ∈ S i, a ∉ T := by
    by_contra! sub
    exact (large i).not_ge ((Set.ncard_le_ncard (show S i ⊆ T from fun _ h ↦ sub _ h)).trans small)
  obtain ⟨a, ha, _⟩ := pick 0 ∅ (by simp)
  obtain ⟨b, hb, ba⟩ := pick 1 {a} (by simp)
  obtain ⟨c, hc, out⟩ := pick 2 {a,b} ((Set.ncard_insert_le _ _).trans (by simp))
  have ca : c ≠ a := fun eq ↦ out (Or.inl eq)
  have cb : c ≠ b := fun eq ↦ out (Or.inr eq)
  change b ≠ a at ba
  refine ⟨![a,b,c], ?_, ?_⟩
  · intro i j eq
    fin_cases i <;> fin_cases j <;> first
      | rfl
      | exact (ba eq).elim
      | exact (ba eq.symm).elim
      | exact (ca eq).elim
      | exact (ca eq.symm).elim
      | exact (cb eq).elim
      | exact (cb eq.symm).elim
  intro i
  fin_cases i
  · exact ha
  · exact hb
  exact hc

/-- If all three predictions miss more than two coordinates outside the
bases, three different misses extend all bases at once. -/
theorem threePredictions : ThreePredictions := by
  intro I J _ _ f D O
  let F := {R | R ⊆ D ∧ Triple f R O}
  have empty : ∅ ∈ F := by
    refine ⟨Set.empty_subset _, ?_⟩
    rw [Triple, rows, Set.image_empty, Submodule.span_empty, finrank_bot, Set.ncard_empty]
    exact ⟨three_bot O, rfl⟩
  obtain ⟨R, ⟨sub, triple⟩, best⟩ := Set.exists_max_image F Set.ncard F.toFinite ⟨_, empty⟩
  obtain ⟨B, ⟨dis, info⟩, basis, cost⟩ := threeCharts_of_basis chartOn _ _ triple.1
  rw [triple.2] at cost
  let A := ⋃ i, B i
  refine ⟨R, sub, triple, A, Set.iUnion_subset fun i ↦ (info i).1, cost, ?_⟩
  intro j hj
  by_cases done : j ∈ R
  · exact ⟨f j, Submodule.subset_span ⟨j, done, rfl⟩, by simp [size]⟩
  choose y mem matchB using fun i ↦ (basis i).2 (f j)
  by_contra! bad
  obtain ⟨e, inj, hits⟩ := pickThree (fun i ↦ support (f j - y i) ∩ (O \ A))
    (fun i ↦ bad (y i) (mem i))
  have ext (i) : Square f (insert j R) (insert (e i) (B i)) :=
    twinExtend f R (B i) ⟨basis i, triple.2⟩ j done (y i) (mem i)
      (fun a ha ↦ (matchB i a ha).symm) (e i) (sub_ne_zero.mp (hits i).1)
  have more : insert j R ∈ F := by
    refine ⟨Set.insert_subset hj sub, ⟨fun i ↦ insert (e i) (B i), ?_,
      fun i ↦ ⟨Set.insert_subset (hits i).2.1 (info i).1, (ext i).1.1⟩⟩, (ext 0).2⟩
    intro i k ne
    apply Set.disjoint_left.mpr
    rintro t (ti|ti) (tk|tk)
    · exact ne (inj (ti.symm.trans tk))
    · exact (hits i).2.2 (Set.mem_iUnion.mpr ⟨k, ti ▸ tk⟩)
    · exact (hits k).2.2 (Set.mem_iUnion.mpr ⟨i, tk ▸ ti⟩)
    exact Set.disjoint_left.mp (dis ne) ti tk
  have le := best _ more
  rw [Set.ncard_insert_of_notMem done] at le
  exact (Nat.lt_irrefl _) le

/-- Pay once for the predictor space, and once for all positions of the
three bases, where predictions need not be accurate. -/
theorem fourCost : FourCost := by
  intro I J _ _ f D k limit
  obtain ⟨R, sub, triple, A, _, cost, predict⟩ := threePredictions f D Set.univ
  let W := center (⊤ : Space I) Aᶜ
  have detect : sees W A := by
    intro x hx zero
    funext i
    by_cases hi : i ∈ A
    · exact zero i hi
    exact (mem_cut.mp hx).2 i hi
  have dim : finrank (ZMod 2) W ≤ A.ncard :=
    ((rankRules W A).1.mp detect).symm.le.trans (Grid.Capacity.card W A)
  refine ⟨rows f R ⊔ W, ?_, ?_⟩
  · have rank := Submodule.finrank_sup_add_finrank_inf_eq (rows f R) W
    rw [triple.2] at rank
    refine ((Nat.le_add_right _ _).trans_eq rank).trans ((Nat.add_le_add le_rfl dim).trans ?_)
    have := limit R sub triple
    omega
  intro j hj
  obtain ⟨y, hy, bound⟩ := predict j hj
  let z := A.indicator (f j - y)
  have mem : z ∈ W := mem_cut.mpr ⟨Submodule.mem_top, fun i hi ↦ Set.indicator_of_notMem hi _⟩
  refine ⟨y+z, Submodule.mem_sup.mpr ⟨y, hy, z, mem, rfl⟩, ?_⟩
  apply le_trans _ bound
  refine Set.ncard_le_ncard ?_
  intro i hit
  have off : i ∉ A := by
    intro hi
    apply hit
    simp [z, hi, add_sub_cancel]
  refine ⟨?_, Set.mem_univ _, off⟩
  simpa [mem_support, z, off] using hit

end GroupOptimization.GeneralDeltaIP.PairRepair
