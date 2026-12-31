import GeneralDeltaIP.Heavy.Family
import GeneralDeltaIP.SetPacking.Results

/-! # Restriction to a subfamily with smaller packing number -/

namespace GroupOptimization.GeneralDeltaIP.Packing

open Finset BrambleWall

variable {V ι : Type} [DecidableEq V] [Fintype ι]
  {D : Digraph V} {P : Finset V → Prop} {k t : ℕ}
  {f : ι → Finset V} {w : ι → ℝ}

/-- In the induction we retain the ambient digraph and its bramble
threshold. The admissible family of supports can shrink at each call. -/
def FamilyBound (D : Digraph V) (k b : ℕ) : Prop :=
  ∀ (P : Finset V → Prop), Limit P k → ∀ {ι : Type} [Fintype ι]
    (f : ι → Finset V) (w : ι → ℝ), (∀ i, P (f i)) →
    (∀ i, SimpleIsStronglyConnectedSet D (f i)) →
    (∀ i, 0 ≤ w i) → Load f w 1 → ∑ i, w i ≤ (b : ℝ)

theorem beside_bound (prev : FamilyBound D k t) (lim : Limit P (k+1)) (adm : ∀ i, P (f i))
    (strong : ∀ i, SimpleIsStronglyConnectedSet D (f i))
    (nn : ∀ i, 0 ≤ w i) (load : Load f w 1) (I : Finset ι)
    (x : ι) (sep : ∀ i ∈ I, Disjoint (f x) (f i)) :
    ∑ i ∈ I, w i ≤ (t : ℝ) := by
  rw [← sum_coe_sort]
  exact prev _ (lim.beside (adm x)) _ _ (fun i ↦ ⟨adm i,sep i i.property⟩)
    (fun i ↦ strong i) (fun i ↦ nn i) (load.restrict nn I)

theorem empty_bound (D : Digraph V) : FamilyBound D 0 1 := by
  intro P lim ι _ f w adm _ _ _
  have : IsEmpty ι := by
    refine ⟨fun i ↦ ?_⟩
    have := lim 1 (fun _ ↦ f i) (fun _ ↦ adm i)
      (fun x y ne ↦ (ne (Subsingleton.elim x y)).elim)
    omega
  simp

/-- If two groups of surviving indices are separated, each can be
tested against a single member of the other. -/
theorem no_split (prev : FamilyBound D k t) (lim : Limit P (k+1)) (adm : ∀ i, P (f i))
    (strong : ∀ i, SimpleIsStronglyConnectedSet D (f i))
    (nn : ∀ i, 0 ≤ w i) (load : Load f w 1) (I : Finset ι)
    (large : 2 * (t : ℝ) < ∑ i ∈ I, w i) (S : Finset V)
    (x : ι) (hx : f x ⊆ S)
    (either : ∀ i ∈ I, f i ⊆ S ∨ Disjoint S (f i)) : ∀ i ∈ I, f i ⊆ S := by
  intro y hy
  by_contra out
  have dy := ((either y hy).resolve_left out).symm
  have inside := beside_bound prev lim adm strong nn load
    (I.filter fun i ↦ f i ⊆ S) y (fun i hi ↦ dy.mono_right (mem_filter.mp hi).2)
  have outside := beside_bound prev lim adm strong nn load
    (I.filter fun i ↦ ¬ f i ⊆ S) x (fun i hi ↦
      ((either i (mem_filter.mp hi).1).resolve_left (mem_filter.mp hi).2).mono_left hx)
  have sum := sum_filter_add_sum_filter_not I (fun i ↦ f i ⊆ S) w
  linarith

end GroupOptimization.GeneralDeltaIP.Packing
