import GeneralDeltaChallenges.MotionBox
import GeneralDeltaIP.SiteMotion.Results

/-! # Combining site rewards and a linear perturbation -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Terrain.Sorted

open Finset Stable.Motion

variable {n s : ℕ} (A : Fin s → Placement n) (D : Fin s → (Fin 3 → ℤ) → Prop)
  (w : Fin s → (Fin 3 → ℤ) → ℤ) (c x z : Fin n → ℤ)

def joint (P N : Finset (Fin n)) : Prop :=
  ∀ j, eligible (A j) (D j) x z P N

private def tiltGain (P : Finset (Fin n)) := ∑ i ∈ P, c i * (z i - x i)

def jointReward (P N : Finset (Fin n)) :=
  (∑ j, reward (A j) (w j) x z P N) + (tiltGain c x z P - tiltGain c x z N)

private theorem tilt_reduce (P N : Finset (Fin n)) :
    tiltGain c x z (P \ N) - tiltGain c x z (N \ P) =
    tiltGain c x z P - tiltGain c x z N := by
  have split (U W : Finset (Fin n)) :
      tiltGain c x z (U \ W) + tiltGain c x z (U ∩ W) = tiltGain c x z U := by
    have dis : Disjoint (U \ W) (U ∩ W) :=
      disjoint_left.mpr fun _ hu hw ↦ (mem_sdiff.mp hu).2 (mem_inter.mp hw).2
    unfold tiltGain
    rw [← sum_union dis]
    simp
  have a := split P N
  have b := split N P
  rw [inter_comm N P] at b
  omega

theorem jointLaw (law : ∀ j, PairReward (eligible (A j) (D j) x z)
    (reward (A j) (w j) x z)) :
    PairReward (joint A D x z) (jointReward A w c x z) where
  empty j := (law j).empty
  union _ _ _ _ h k j := (law j).union (h j) (k j)
  inter _ _ _ _ h k j := (law j).inter (h j) (k j)
  reduce _ _ h j := (law j).reduce (h j)
  zero := by simp [jointReward, fun j ↦ (law j).zero]
  sup P N Q M h k := by
    have modular (U W : Finset (Fin n)) : tiltGain c x z (U ∪ W) + tiltGain c x z (U ∩ W) =
        tiltGain c x z U + tiltGain c x z W := sum_union_inter
    have sum := sum_le_sum (s := univ) (fun j _ ↦ (law j).sup (h j) (k j))
    rw [sum_add_distrib, sum_add_distrib] at sum
    unfold jointReward
    linarith only [sum, modular P Q, modular N M]
  improve P N h := by
    unfold jointReward
    rw [tilt_reduce]
    exact add_le_add_left (sum_le_sum fun j _ ↦ (law j).improve (h j)) _

private theorem tilt_sum (U : Finset (Fin n)) : tiltGain c x z U =
    ∑ i, if i ∈ U then c i * (z i - x i) else 0 := by
  rw [← sum_filter]
  simp [tiltGain]

private theorem tilt_turn (P N : Finset (Fin n)) :
    (∑ i, c i * turn x z P N i) - (∑ i, c i * z i) =
      tiltGain c x z P - tiltGain c x z N := by
  rw [tilt_sum, tilt_sum, ← sum_sub_distrib, ← sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  unfold turn
  split_ifs <;> ring

private theorem tilt_push (P : Finset (Fin n)) :
    (∑ i, c i * push x z P i) - (∑ i, c i * x i) = 2 * tiltGain c x z P := by
  rw [tilt_sum, ← sum_sub_distrib, mul_sum]
  apply sum_congr rfl
  intro i _
  unfold push
  split_ifs <;> ring

variable {A D w c x z}

theorem joint_turn (A : Fin s → Placement n) (D : Fin s → (Fin 3 → ℤ) → Prop)
    (w : Fin s → (Fin 3 → ℤ) → ℤ) (c : Fin n → ℤ)
    (even : ∀ i, x i % 2 = 0) (near : ∀ i, |z i - x i| ≤ 1)
    {P N} (sep : Disjoint P N) :
    (joint A D x z P N ↔ legal A D (turn x z P N)) ∧
    jointReward A w c x z P N = val A w c (turn x z P N) - val A w c z := by
  have layers j := layers_turn (A j) even near sep
  constructor
  · simp only [joint, eligible, legal, fun j ↦ (layers j).1, fun j ↦ (layers j).2]
  · simp only [jointReward, reward, val, fun j ↦ (layers j).1, fun j ↦ (layers j).2,
      sum_sub_distrib, sum_add_distrib]
    linarith only [tilt_turn c x z P N]

/-- The pushed center is even. Its two layers therefore coincide, so
its change in doubled score bounds twice the outward reward. -/
theorem joint_push (c : Fin n → ℤ)
    (sm : ∀ j, ∀ {h r}, D j h → D j r → D j (h ⊓ r) ∧ D j (h ⊔ r) ∧
      w j h + w j r ≤ w j (h ⊓ r) + w j (h ⊔ r))
    (even : ∀ i, x i % 2 = 0) (near : ∀ i, |z i - x i| ≤ 1)
    (dx : legal A D x) (dz : legal A D z) {P N} (sep : Disjoint P N)
    (ok : joint A D x z P N) :
    joint A D x z ∅ N ∧ legal A D (push x z P) ∧
      2 * jointReward A w c x z P N ≤
        2 * jointReward A w c x z ∅ N + val A w c (push x z P) - val A w c x := by
  have localBound j := ((siteMotion (A j) (sm j) even near
    (dx j).1 (dz j).1 (dz j).2).2 P N sep).2.2 (ok j)
  have both j := layers_even (A j) (push_even (z := z) even P)
  refine ⟨fun j ↦ (localBound j).1, ?_, ?_⟩
  · intro j
    rw [both]
    exact ⟨(localBound j).2.1, (localBound j).2.1⟩
  · have bound := sum_le_sum (s := univ) (fun j _ ↦ (localBound j).2.2)
    rw [sum_sub_distrib, sum_add_distrib] at bound
    simp only [jointReward, val, both, fun j ↦ layers_even (A j) even,
      sum_add_distrib, show tiltGain c x z ∅ = 0 by simp [tiltGain]]
    linarith only [bound, tilt_push c x z P]

end GroupOptimization.GeneralDeltaIP.Terrain.Sorted
