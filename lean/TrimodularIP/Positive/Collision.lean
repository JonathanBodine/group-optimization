import TrimodularIP.Positive.Independent

/-! # Collisions among independent samples in §10

Normalize site weights by their total. Two independent draws coincide
with probability at most the largest atom. Apply the product union
bound to all ordered pairs of distinct sample indices.
-/

set_option autoImplicit false
noncomputable section

namespace GroupOptimization.TrimodularIP.Positive.Independent

open Finset Function Filter
open scoped Classical Topology

variable {ι : Type} [Fintype ι] {w : ι → ℝ}

def normalized (w : ι → ℝ) (i : ι) : ℝ := w i / ∑ j, w j

theorem collision_two (p : ι → ℝ) :
    failure p (fun x : Fin 2 → ι ↦ x 0 ≠ x 1) = ∑ i, p i * p i := by
  unfold failure
  have he : (fun i j : Fin 2 ↦ Classical.propDecidable (i = j)) = instDecidableEqFin 2 :=
    Subsingleton.elim _ _
  rw [he]
  calc
    _ = ∑ t : ι × ι, if t.1 ≠ t.2 then 0 else p t.1 * p t.2 := by
      apply Fintype.sum_equiv (finTwoArrowEquiv ι)
      intro x
      simp [joint,Fin.prod_univ_two,finTwoArrowEquiv]
    _ = _ := by
      rw [Fintype.sum_prod_type]
      apply sum_congr rfl
      intro i _
      rw [sum_eq_single i]
      · simp
      · intro j _ hj
        simp [Ne.symm hj]
      · simp

/-- Valid for all sample sizes, including the two vacuous cases. -/
theorem collision_bound (hw : ∀ i, 0 ≤ w i) (hu : ∀ i, w i ≤ 1)
    (hs : 0 < ∑ i, w i) (m : ℕ) :
    failure (normalized w) (fun x : Fin m → ι ↦ Injective x) ≤
      (m : ℝ)^2 / ∑ i, w i := by
  have hn (i) : 0 ≤ normalized w i := div_nonneg (hw i) hs.le
  have hp : ∑ i, normalized w i = 1 := by
    unfold normalized
    rw [← sum_div,div_self hs.ne']
  have hb : (∑ i, normalized w i * normalized w i) ≤ 1 / ∑ i, w i := by
    calc
      _ ≤ ∑ i, normalized w i * (1 / ∑ j, w j) :=
        sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left
          (div_le_div_of_nonneg_right (hu i) hs.le) (hn i)
      _ = _ := by rw [← sum_mul,hp,one_mul]
  have he : (fun x : Fin m → ι ↦ Injective x) =
      (fun x ↦ ∀ u : Fin 2 → Fin m, Injective u → (x ∘ u) 0 ≠ (x ∘ u) 1) := by
    funext x
    apply propext
    constructor
    · exact fun hx u h ↦ (hx.comp h).ne zero_ne_one
    intro hx i j h
    by_contra hne
    apply hx ![i,j] _ h
    intro a b
    fin_cases a <;> fin_cases b <;> simp [hne,Ne.symm hne]
  rw [he]
  refine (union_bound hn hp (Fin m) (fun x : Fin 2 → ι ↦ x 0 ≠ x 1)).trans ?_
  rw [collision_two,Fintype.card_fin,Fintype.card_fin]
  simpa only [← mul_div_assoc,mul_one] using mul_le_mul_of_nonneg_left hb
    (sq_nonneg (m : ℝ))

/-- For a fixed number of samples the collision probability is o(1).
Both the site type and the distribution may vary along the filter. -/
theorem collision_limit {α : Type} {l : Filter α} {I : α → Type} [∀ t, Fintype (I t)]
    {μ : ∀ t, I t → ℝ}
    (hw : ∀ᶠ t in l, ∀ i, 0 ≤ μ t i ∧ μ t i ≤ 1)
    (hs : Tendsto (fun t ↦ ∑ i, μ t i) l atTop) (m : ℕ) :
    Tendsto (fun t ↦ failure (normalized (μ t)) (fun x : Fin m → I t ↦ Injective x))
      l (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (tendsto_const_nhds.div_atTop (a := (m:ℝ)^2) hs) ?_ ?_
  · filter_upwards [hw,hs.eventually (eventually_gt_atTop 0)] with t h ht
    exact failure_nonneg (fun i ↦ div_nonneg (h i).1 ht.le) _
  filter_upwards [hw,hs.eventually (eventually_gt_atTop 0)] with t h ht
  exact collision_bound (fun i ↦ (h i).1) (fun i ↦ (h i).2) ht m

end GroupOptimization.TrimodularIP.Positive.Independent

