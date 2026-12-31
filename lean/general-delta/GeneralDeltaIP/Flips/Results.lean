import GeneralDeltaIP.Flips.Halfway
import GroupOptimization.CongruencySubmodular.PositiveTransversal

/-! # Positive transversals inside independent flips -/

namespace GroupOptimization.GeneralDeltaIP.Stable

open Finset
open scoped Classical

open GroupOptimization.Positive CongruencySubmodular

variable {V H : Type} [DecidableEq V] [Fintype V] [AddCommGroup H] [Fintype H]
    {G : Graph V} {A Y D : Finset V} {w : V → ℤ} {l : V → H}

omit [Fintype V] [Fintype H] in
private theorem zero_gain (best : wins G A w l Y) (ind : Independent G (flip Y D))
    {U : Finset V} (sub : U ⊆ D) (cl : closed G A Y U)
    (zero : ∑ i ∈ U, signed Y l i = 0) : (market G A w Y).gain U ≤ 0 := by
  have eq := sub_eq_zero.mp ((flip_gain Y U l).trans zero)
  have bd := best.2.2 _ (flip_subset best.1 cl.1) (cl.independent sub best.2.1 ind) eq
  exact (flip_gain Y U w).symm.trans_le (sub_nonpos.mpr bd)

private theorem gain_le (G : Graph V) (A Y D : Finset V) (w : V → ℤ) :
    (market G A w Y).gain D ≤ budget w := by
  calc
    _ ≤ ∑ i ∈ D, |w i| := by
      refine sum_le_sum fun i _ ↦ ?_
      change signed Y w i ≤ |w i|
      unfold signed
      split
      · exact neg_le_abs _
      · exact le_abs_self _
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ ↦ abs_nonneg _

/-- On closed subsets of a fixed feasible flip the gain is modular.
The signed labels of a zero-sum subset certify that its flip is an
admissible competitor to the optimum. -/
private theorem hit_closed (best : wins G A w l Y) (ind : Independent G (flip Y D)) :
    ∃ P : Finset V, P.card ≤ 12 * (Fintype.card H - 1) ∧
      ∀ U ⊆ D, closed G A Y U → Disjoint U P → (market G A w Y).gain U ≤ 0 := by
  let L := univ.filter fun U ↦ U ⊆ D ∧ closed G A Y U
  let F := fun U ↦ ((market G A w Y).gain U : ℝ)
  have mem (U) : U ∈ L ↔ U ⊆ D ∧ closed G A Y U := by simp [L]
  have ring : RingFamily L := by
    constructor
    · intro U hu T ht
      obtain ⟨u,cu⟩ := (mem U).mp hu
      obtain ⟨t,ct⟩ := (mem T).mp ht
      exact (mem _).mpr ⟨union_subset u t, cu.union ct⟩
    · intro U hu T ht
      obtain ⟨u,cu⟩ := (mem U).mp hu
      exact (mem _).mpr ⟨inter_subset_left.trans u, cu.inter ((mem T).mp ht).2⟩
  have empty : ∅ ∈ L := (mem _).mpr (by simp [closed])
  have sm : Supermodular L F := by
    intro U T _ _
    simp only [Pi.neg_apply, F, Market.gain, ← neg_add, ← Int.cast_add]
    rw [add_comm (∑ i ∈ U ∩ T, (market G A w Y).g i), sum_union_inter]
  have zero (U) (hu : U ∈ L) (hz : ∑ i ∈ U, signed Y l i = 0) : F U ≤ 0 := by
    obtain ⟨sub,cl⟩ := (mem _).mp hu
    exact Int.cast_nonpos.mpr (zero_gain best ind sub cl hz)
  obtain ⟨P, size, hit⟩ := positiveTransversal V H L F (signed Y l) ring empty sm
    (by simp [F, Market.gain]) zero
  refine ⟨P, size, ?_⟩
  intro U sub cl disj
  by_contra! pos
  obtain ⟨i, hi⟩ := hit U ((mem U).mpr ⟨sub, cl⟩) (Int.cast_pos.mpr pos)
  exact disjoint_left.mp disj (mem_inter.mp hi).1 (mem_inter.mp hi).2

theorem flipRules : FlipRules := by
  intro V H _ _ _ _ g G A w l Y size best
  refine ⟨?_, fun h k ↦ closed.union h k, fun h k ↦ closed.inter h k,
    fun h ↦ closed_of_flip h.1 h.2, fun _ ↦ gain_le .., ?_⟩
  · simp [market, closed]
  · intro D real
    obtain ⟨P, bound, hit⟩ := hit_closed best real.2
    exact ⟨P, by omega, hit⟩

end GroupOptimization.GeneralDeltaIP.Stable
