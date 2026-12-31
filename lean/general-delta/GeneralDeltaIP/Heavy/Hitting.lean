import GeneralDeltaIP.Heavy.Induction
import GeneralDeltaIP.LiveCore.Results

/-!
# The bramble hitting number

Each deletion of fewer than t vertices leaves a majority of the
weight. If the remaining weight also exceeds twice the previous
induction bound, it lies in one strong component.
-/

namespace GroupOptimization.GeneralDeltaIP.Packing

open Finset BrambleWall

variable {V ι : Type} [Fintype V] [DecidableEq V] [Fintype ι]
  {D : Digraph V} {P : Finset V → Prop} {k b t : ℕ}
  {f : ι → Finset V} {w : ι → ℝ}

theorem heavy_hitting (prev : FamilyBound D k b) (lim : Limit P (k+1)) (adm : ∀ i, P (f i))
    (strong : ∀ i, SimpleIsStronglyConnectedSet D (f i))
    (nn : ∀ i, 0 ≤ w i) (load : Load f w 1)
    (large : 2 * (b : ℝ) + 2 * (t : ℝ) < ∑ i, w i) :
    SimpleHittingNumberGe (heavy D f w) t := by
  intro X hit
  by_contra! small
  let I := univ.filter (fun i ↦ Disjoint (f i) X)
  have remain : (∑ i, w i) ≤ (∑ i ∈ I, w i) + X.card := by
    simpa only [mul_one] using load.deletion nn X
  have hx : (X.card : ℝ) < t := by exact_mod_cast small
  have enough : 2 * (b : ℝ) < ∑ i ∈ I, w i := by linarith
  have hI : I.Nonempty := by
    by_contra! h
    rw [h,sum_empty] at enough
    exact enough.not_ge (by positivity)
  obtain ⟨x,hx'⟩ := hI
  obtain ⟨S,hs,free,sub,all⟩ := maximal_strong strong_union (strong x) (mem_filter.mp hx').2
  have incl := no_split prev lim adm strong nn load I enough S x sub
    (fun i hi ↦ all _ (strong i) (mem_filter.mp hi).2)
  have le : (∑ i ∈ I, w i) ≤ ∑ i ∈ univ.filter (fun i ↦ f i ⊆ S), w i :=
    sum_le_sum_of_subset_of_nonneg (fun i hi ↦ mem_filter.mpr ⟨mem_univ i,incl i hi⟩)
      (fun i _ _ ↦ nn i)
  have hS : S ∈ heavy D f w :=
    (mem_heavy _ _ _).mpr ⟨hs,by linarith [Nat.cast_nonneg (α := ℝ) b]⟩
  exact (hit S hS).ne_empty (disjoint_iff_inter_eq_empty.mp free)

/-- A single threshold for the ambient graph suffices throughout the
induction, including for subfamilies supported in proper regions. -/
theorem bounded_by_hitting (t k : ℕ) :
    ∃ b : ℕ, 0 < b ∧ ∀ {V : Type} [Fintype V] [DecidableEq V] (D : Digraph V),
      (∀ B, SimpleIsIntersectingBramble D B → ¬ SimpleHittingNumberGe B t) →
        FamilyBound D k b := by
  induction k with
  | zero => exact ⟨1,zero_lt_one,fun D _ ↦ empty_bound D⟩
  | succ k ih =>
    obtain ⟨b,hb,prev⟩ := ih
    refine ⟨2*b + 2*t,by omega,?_⟩
    intro V _ _ D avoid P lim ι _ f w adm strong nn load
    by_contra! large
    apply avoid _ (heavy_bramble strong nn)
    exact heavy_hitting (prev D avoid) lim adm strong nn load (by exact_mod_cast large)

end GroupOptimization.GeneralDeltaIP.Packing
