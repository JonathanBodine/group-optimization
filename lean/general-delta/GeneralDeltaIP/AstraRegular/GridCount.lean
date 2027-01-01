import GeneralDeltaIP.AstraRegular.GridLoss

/-! # Linear point density for excluded grids -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Astra.Regular.FiniteGrid

open Binary Function Module
open Grid (Edge Vertex)
open scoped Classical

open Finset Matrix
open Grid (FullyLinked)

variable {𝕜 : Type} [Field 𝕜]

section

variable {E : Type} [Fintype E] {U : Space 𝕜 E} {D : Set E} {e : E}
    {F G : Set (Set E)} {n j c : ℕ}

theorem layerBound [Fintype 𝕜] : LayerBound 𝕜 := layerBound_of_growth layerGrowth

theorem goodLimit [Fintype 𝕜] : GoodLimit 𝕜 := goodLimit_of_bound layerBound

namespace Averaging

theorem small_pin (U : Space 𝕜 E) (live : e ∉ hull U ∅) :
    finrank 𝕜 (center U {e}) < finrank 𝕜 U := by
  have eq := Padded.dimension U {e}
  rw [rank_one_iff.mpr live] at eq
  omega

theorem projected_le (U : Space 𝕜 E) (F : Set (Set E)) (e : E) :
    (reduceAt U F e).ncard ≤ F.ncard := by
  unfold reduceAt
  exact (Set.ncard_image_le (Set.toFinite _)).trans (Set.ncard_le_ncard (fun _ h ↦ h.1))

theorem strict (U : Space 𝕜 E) (nonempty : D.Nonempty) (fail : c * F.ncard < G.ncard)
    (small : ∀ e ∈ D, (reduceAt U G e).ncard ≤ c * (reduceAt U F e).ncard) :
    c * totalLoss U F D < totalLoss U G D := by
  unfold totalLoss
  rw [Finset.mul_sum]
  apply Finset.sum_lt_sum_of_nonempty (Set.toFinset_nonempty.mpr nonempty)
  intro e he
  have bound := small e (Set.mem_toFinset.mp he)
  have le := Nat.mul_le_mul_left c (projected_le U F e)
  rw [Nat.mul_sub]
  omega

theorem upper [Fintype 𝕜] (loss : LossBounds 𝕜) (rep : Simplifies U D) (lvl : Level U j F)
    (next : (above U j F).ncard ≤ c * F.ncard) :
    totalLoss U F D ≤ (Fintype.card 𝕜 ^ j + flatCost 𝕜 (j+1) * c) * F.ncard := by
  refine (loss U j F D lvl rep).2.trans ?_
  rw [add_mul,mul_assoc]
  exact Nat.add_le_add le_rfl (Nat.mul_le_mul_left _ next)

end Averaging

end

section

variable {E : Type} [Fintype E] {U : Space 𝕜 E} {D : Set E} {e : E}
    {F G : Set (Set E)} {n j c : ℕ}

namespace Averaging

def GrowthAt (𝕜 : Type) [Field 𝕜] (n j c : ℕ) :=
  ∀ {E : Type} [Fintype E] (U : Space 𝕜 E) (F : Set (Set E)),
    OmitBoth n U → Quality U j F → (above U j F).ncard ≤ c * F.ncard

theorem lower [Fintype 𝕜] (loss : LossBounds 𝕜) (next : GrowthAt 𝕜 n (j+1) c) {U : Space 𝕜 E} {F : Set (Set E)}
    (excluded : OmitBoth n U)
    (family : Quality U j F) :
    (above U j F).ncard ≤ (Fintype.card 𝕜 ^ (j+1) + flatCost 𝕜 (j+2) * c) * F.ncard := by
  obtain ⟨D,rep⟩ := representatives U
  obtain ⟨up,small⟩ := upperQuality U j F family
  have bound := upper loss rep up.1 (next U _ excluded up)
  have large := (loss U j F D family.1 rep).1
  by_contra! fail
  have ne : D.Nonempty := by
    by_contra! empty
    have none : totalLoss U F D = 0 := by simp [totalLoss,empty]
    omega
  have bad := strict U ne fail (fun e he ↦ (Set.ncard_le_ncard (small e).2).trans
    (lower loss next (paddedExclusion n U {e} excluded).1 (small e).1))
  exact bad.not_ge (bound.trans (Nat.mul_le_mul_left _ large))
termination_by finrank 𝕜 U
decreasing_by exact small_pin U (rep_live rep he)

theorem descend [Fintype 𝕜] (loss : LossBounds 𝕜) (n j : ℕ) : ∃ c, GrowthAt 𝕜 n j c := by
  let K := (n+1)^2 + Fintype.card 𝕜 ^ ((n+1)^2)
  by_cases high : K ≤ j
  · refine ⟨0,?_⟩
    intro E _ U F excluded family
    have empty : above U j F = ∅ := by
      apply Set.eq_empty_of_forall_notMem
      intro Q h
      have le := goodLimit n U Q excluded ((upperQuality U j F family).1.2 Q h)
      rw [h.2.1] at le
      exact (not_lt.mpr high) le
    simp [empty]
  obtain ⟨c,next⟩ := descend loss n (j+1)
  exact ⟨_,fun _ _ excl fam ↦ lower loss next excl fam⟩
termination_by ((n+1)^2 + Fintype.card 𝕜 ^ ((n+1)^2)) - j
decreasing_by unfold K at high; omega

end Averaging

theorem growthBound_of_loss [Fintype 𝕜] (loss : LossBounds 𝕜) : GrowthBound 𝕜 := by
  intro n _ j _
  exact Averaging.descend loss n j

end

section

variable {E : Type} [Fintype E] {U : Space 𝕜 E} {D : Set E} {e : E}
    {F G : Set (Set E)} {n j c : ℕ}

theorem lossBounds [Fintype 𝕜] : LossBounds 𝕜 := lossBounds_of_formula collide lossFormula

theorem growthBound [Fintype 𝕜] : GrowthBound 𝕜 := growthBound_of_loss lossBounds

namespace Averaging

omit [Fintype E] in
theorem quality_points (U : Space 𝕜 E) (X : Set E) : Quality U 1 (Points U X) :=
  ⟨fun _ h ↦ ⟨h.1,h.2.1⟩,fun _ h ↦ Good.one h.1 h.2.1⟩

theorem pick {X : Set E} {a : ℕ} (pos : 0 < pts U X) (flat : Flat U X)
    (rep : Simplifies U D) (bound : totalLoss U (Points U X) D ≤ a * pts U X) :
    ∃ e ∈ D ∩ X, pts U X ≤ a + (reduceAt U (Points U X) e).ncard := by
  have count := reps_in_flat rep flat
  generalize eq : D ∩ X = R at count ⊢
  have nonempty : R.toFinset.Nonempty := by
    rw [← count,← Loss.card] at pos
    exact Finset.card_pos.mp pos
  have inc : R.toFinset ⊆ D.toFinset :=
    fun _ h ↦ Set.mem_toFinset.mpr (eq.symm.subset (Set.mem_toFinset.mp h)).1
  have sum : totalLoss U (Points U X) R ≤ totalLoss U (Points U X) D :=
    Finset.sum_le_sum_of_subset inc
  by_contra! bad
  have lt : (∑ _e ∈ R.toFinset, a) < totalLoss U (Points U X) R := by
    apply Finset.sum_lt_sum_of_nonempty nonempty
    intro e he
    exact Nat.lt_sub_iff_add_lt.mpr (bad e (Set.mem_toFinset.mp he))
  rw [Finset.sum_const,smul_eq_mul,Loss.card,count,mul_comm] at lt
  exact lt.not_ge (sum.trans bound)

theorem flat_density [Fintype 𝕜] (bound : GrowthAt 𝕜 n 1 c) {U : Space 𝕜 E} {X : Set E}
    (excluded : OmitBoth n U) (flat : Flat U X) :
    pts U X ≤ (Fintype.card 𝕜 ^ 1 + flatCost 𝕜 2 * c) * rk U X := by
  by_cases pos : 0 < pts U X
  · obtain ⟨D,rep⟩ := representatives U
    have level := quality_points U X
    obtain ⟨e,⟨hd,hx⟩,le⟩ := pick pos flat rep
      (upper lossBounds rep level.1 (bound U _ excluded level))
    have preserve : Flat (center U {e}) X := by
      rw [Flat,hull_center,Set.union_singleton,Set.insert_eq_of_mem hx]
      exact flat
    have subset : reduceAt U (Points U X) e ⊆ Points (center U {e}) X := by
      intro P hp
      obtain ⟨f,r⟩ := (level.reduced e).1 _ hp
      refine ⟨f,r,?_⟩
      obtain ⟨R,⟨hr,_⟩,rfl⟩ := hp
      exact hull_mono _ (hr.2.2.trans (show hull U X = X from flat).subset)
    have small := flat_density bound (paddedExclusion n U {e} excluded).1 preserve
    have dim := Outside.pin_rank U {e} X
    rw [rank_one_iff.mpr (rep_live rep hd),Set.union_singleton,Set.insert_eq_of_mem hx] at dim
    have count := (Set.ncard_le_ncard subset).trans small
    rw [← dim,mul_add,mul_one,add_comm]
    exact le.trans (Nat.add_le_add le_rfl count)
  exact (Nat.eq_zero_of_not_pos pos).trans_le (Nat.zero_le _)
termination_by finrank 𝕜 U
decreasing_by exact small_pin U (rep_live rep hd)

end Averaging

end

section

theorem density [Fintype 𝕜] : Density 𝕜 := by
  intro n hn
  obtain ⟨c,bound⟩ := growthBound (𝕜 := 𝕜) n hn 1 le_rfl
  refine ⟨Fintype.card 𝕜 ^ 1 + flatCost 𝕜 2 * c, by have h := Fintype.card_pos (α := 𝕜); rw [pow_one]; omega,?_⟩
  intro E _ U excluded F
  have h := Averaging.flat_density (n := n) (c := c) bound excluded (flat_hull U F)
  rw [rank_hull] at h
  exact (pts_mono U (sub_hull U F)).trans h

end

end GroupOptimization.GeneralDeltaIP.Astra.Regular.FiniteGrid
