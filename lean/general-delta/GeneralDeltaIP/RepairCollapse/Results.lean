import GeneralDeltaChallenges.RepairCollapse
import GeneralDeltaIP.RepairChart.Results
import GeneralDeltaIP.RepairBasics.Results
import GeneralDeltaIP.PairGeneration.Pin

/-! # Eliminating a pair-generated kernel without increasing weight -/

namespace GroupOptimization.GeneralDeltaIP.PairRepair

open Relations Block Function
open scoped Classical

variable {M : Type} [Fintype M] {W : Space M} {B : Set M}

/-- A unit reading of a chart is light. Pinning the other chart positions
leaves just one nonzero word, and preserves generation by light words. -/
private theorem light_unit (gen : Generated W) (basis : chart W B)
    {i : M} (hi : i ∈ B) {x : Bits M} (mem : x ∈ W)
    (read : ∀ j ∈ B, x j = (Pi.single i 1 : Bits M) j) : wt x ≤ 2 := by
  let V := center W (B \ {i})
  have one : x i = 1 := by simp [read i hi]
  have inV : x ∈ V := mem_cut.mpr ⟨mem,
    fun j hj ↦ (read j hj.1).trans (Pi.single_eq_of_ne hj.2 _)⟩
  by_contra large
  have trivial : Submodule.span (ZMod 2) (light V) ≤ ⊥ := by
    apply Submodule.span_le.mpr
    rintro y ⟨hy,small⟩
    change y = 0
    obtain ⟨inside,off⟩ := mem_cut.mp hy
    by_cases zero : y i = 0
    · apply basis.1 _ inside
      intro j hj
      by_cases eq : j = i
      · rwa [eq]
      exact off j ⟨hj,eq⟩
    have same : y = x := by
      apply basis.1.agree inside mem
      intro j hj
      by_cases eq : j = i
      · rw [eq,one]
        exact (by decide : ∀ t : ZMod 2, t ≠ 0 → t = 1) _ zero
      rw [off j ⟨hj,eq⟩,read j hj,Pi.single_eq_of_ne eq]
    exact (large (same ▸ small)).elim
  have vanish : x = 0 := trivial (pinOutputs W _ gen inV)
  exact one_ne_zero (one.symm.trans (congrFun vanish i))

private theorem weight_bound (h : Bits M →ₗ[ZMod 2] Bits M)
    (unit : ∀ i, wt (h (Pi.single i 1)) ≤ 1) (x : Bits M) : wt (h x) ≤ wt x := by
  induction x using WellFounded.induction (measure (@wt M)).wf with
  | h x ih =>
    by_cases zero : x = 0
    · rw [zero,map_zero]
    obtain ⟨i,hi⟩ := Function.ne_iff.mp zero
    have one := (by decide : ∀ t : ZMod 2, t ≠ 0 → t = 1) (x i) hi
    let y : Bits M := x - Pi.single i 1
    have less : support y ⊂ support x := by
      have off : y i = 0 := by simp [y,one]
      refine ⟨?_,fun sub ↦ sub hi off⟩
      intro j hj
      have ne : j ≠ i := fun eq ↦ hj (eq.symm ▸ off)
      change y j ≠ 0 at hj
      simpa [y,ne,Pi.single_eq_of_ne ne] using hj
    have lt : wt y < wt x := Set.ncard_lt_ncard less
    have restore : h x = h y + h (Pi.single i 1) := by rw [← map_add,sub_add_cancel]
    rw [restore]
    exact (Set.ncard_le_ncard (support_add _ _)).trans ((Set.ncard_union_le _ _).trans
      ((Nat.add_le_add (ih y lt) (unit i)).trans lt))

/-- Subtract the unique word in W that matches the chart coordinates. -/
private theorem collapse_chart (gen : Generated W) :
    ∃ h, Collapse W h ∧ ∀ x, x - h x ∈ W := by
  obtain ⟨B,_,basis,_⟩ := chartOn W Set.univ (fun _ _ zero ↦ funext fun i ↦ zero i trivial)
  choose p mem read using basis.2
  let P : Bits M →ₗ[ZMod 2] Bits M :=
    { toFun := p
      map_add' := fun x y ↦ basis.1.agree (mem _) (W.add_mem (mem x) (mem y))
        (fun j hj ↦ by simp [read _ j hj])
      map_smul' := fun a x ↦ basis.1.agree (mem _) (W.smul_mem a (mem x))
        (fun j hj ↦ by simp [read _ j hj]) }
  let h := LinearMap.id - P
  have eval (x) : h x = x - p x := rfl
  refine ⟨h,⟨?_,weight_bound h ?_⟩,?_⟩
  · ext x
    rw [LinearMap.mem_ker,eval,sub_eq_zero]
    exact ⟨fun eq ↦ eq.symm ▸ mem x,fun hx ↦ basis.1.agree hx (mem x)
      (fun j hj ↦ (read x j hj).symm)⟩
  · intro i
    let x : Bits M := Pi.single i 1
    change wt (h x) ≤ 1
    rw [eval]
    by_cases hi : i ∈ B
    · have light := light_unit gen basis hi (mem x) (read x)
      have one : p x i = 1 := by simp [read x i hi,x]
      have sub : support (x - p x) ⊆ support (p x) \ {i} := by
        intro j hj
        change x j - p x j ≠ 0 at hj
        have ne : j ≠ i := by
          rintro rfl
          exact hj (sub_eq_zero.mpr (by simp [x,one]))
        exact ⟨fun hz ↦ hj (sub_eq_zero.mpr ((Pi.single_eq_of_ne ne _).trans hz.symm)),ne⟩
      apply (Set.ncard_le_ncard sub).trans
      have hit : i ∈ support (p x) := fun zero ↦ one_ne_zero (one.symm.trans zero)
      rw [Set.ncard_sdiff_singleton_of_mem hit]
      unfold wt at light
      omega
    have zero : p x = 0 := basis.1 _ (mem x) fun j hj ↦
      (read x j hj).trans (Pi.single_eq_of_ne (fun eq : j = i ↦ hi (eq ▸ hj)) _)
    rw [zero,sub_zero]
    have sub : support x ⊆ {i} := fun j hj ↦
      by_contra fun ne ↦ hj (Pi.single_eq_of_ne ne _)
    exact (Set.ncard_le_ncard sub).trans_eq (Set.ncard_singleton _)
  intro x
  rw [eval,sub_sub_cancel]
  exact mem x

theorem collapsePairs : CollapsePairs := by
  intro M _ W gen
  obtain ⟨h,ok,_⟩ := collapse_chart gen
  exact ⟨h,ok⟩

theorem collapseEven : CollapseEven := by
  intro M _ W gen even
  obtain ⟨h,ok,rem⟩ := collapse_chart gen
  refine ⟨h,ok,fun x ↦ ?_⟩
  have zero := even _ (rem x)
  simp only [Pi.sub_apply,Finset.sum_sub_distrib] at zero
  exact (sub_eq_zero.mp zero).symm

end GroupOptimization.GeneralDeltaIP.PairRepair
