import GeneralDeltaIP.Paper3.StrandsHeight

/-!
# Linear density by descending induction on the rank of good flats
-/

noncomputable section

set_option autoImplicit false

namespace GroupOptimization.GeneralDeltaIP.Paper.S3

namespace Strand

open Function Rank
open scoped Classical

variable {q : ℕ}

def GrowthBound (q : ℕ) : Prop :=
  ∀ n : ℕ, 1 ≤ n → ∀ j : ℕ, 1 ≤ j → ∃ c : ℕ,
    ∀ {E : Type} [Fintype E] (U : Rank E) (F : Set (Set E)),
      Avoids n q U.rk → Quality U j F → (above U j F).ncard ≤ c * F.ncard

def Density (q : ℕ) : Prop :=
  ∀ n : ℕ, 1 ≤ n → ∃ a : ℕ, 1 ≤ a ∧ ∀ {E : Type} [Fintype E] (U : Rank E),
    Avoids n q U.rk → ∀ F : Set E, pts U F ≤ a * rk U F

variable {E : Type} [Fintype E] {U : Rank E} {D : Set E} {e : E}
    {F G : Set (Set E)} {n j c : ℕ}

namespace Averaging

theorem small_pin (U : Rank E) (live : e ∉ hull U ∅) :
    rk (center U {e}) Set.univ < U.rk Set.univ := by
  have eq := center_inside U (Set.subset_univ {e})
  rw [rank_one_iff.mpr live] at eq
  omega

theorem projected_le (U : Rank E) (F : Set (Set E)) (e : E) :
    (reduceAt U F e).ncard ≤ F.ncard := by
  unfold reduceAt
  exact (Set.ncard_image_le (Set.toFinite _)).trans (Set.ncard_le_ncard (fun _ h ↦ h.1))

theorem strict (U : Rank E) (nonempty : D.Nonempty) (fail : c * F.ncard < G.ncard)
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

theorem upper (excl : Avoids n q U.rk) (loss : LossBounds q) (rep : Simplifies U D) (lvl : Level U j F)
    (next : (above U j F).ncard ≤ c * F.ncard) :
    totalLoss U F D ≤ ((q+2) ^ j + flatCost q (j+1) * c) * F.ncard := by
  refine (loss n U j F D excl lvl rep).2.trans ?_
  rw [add_mul,mul_assoc]
  exact Nat.add_le_add le_rfl (Nat.mul_le_mul_left _ next)

end Averaging

namespace Averaging

def GrowthAt (n q j c : ℕ) :=
  ∀ {E : Type} [Fintype E] (U : Rank E) (F : Set (Set E)),
    Avoids n q U.rk → Quality U j F → (above U j F).ncard ≤ c * F.ncard

theorem lower (loss : LossBounds q) (next : GrowthAt n q (j+1) c) {U : Rank E} {F : Set (Set E)}
    (excluded : Avoids n q U.rk)
    (family : Quality U j F) :
    (above U j F).ncard ≤ ((q+2) ^ (j+1) + flatCost q (j+2) * c) * F.ncard := by
  obtain ⟨D,rep⟩ := simplifies U
  obtain ⟨up,small⟩ := upperQuality U j F family
  have bound := upper excluded loss rep up.1 (next U _ excluded up)
  have large := (loss n U j F D excluded family.1 rep).1
  by_contra! fail
  have ne : D.Nonempty := by
    by_contra! empty
    have none : totalLoss U F D = 0 := by simp [totalLoss,empty]
    omega
  have bad := strict U ne fail (fun e he ↦ (Set.ncard_le_ncard (small e).2).trans
    (lower loss next (excluded.pin {e}) (small e).1))
  exact bad.not_ge (bound.trans (Nat.mul_le_mul_left _ large))
termination_by U.rk Set.univ
decreasing_by exact small_pin U (rep_live rep he)

theorem descend (loss : LossBounds q) (n j : ℕ) : ∃ c, GrowthAt n q j c := by
  let K := (n+1)^2 + (q+2) ^ ((n+1)^2)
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
termination_by ((n+1)^2 + (q+2) ^ ((n+1)^2)) - j
decreasing_by unfold K at high; omega

end Averaging

theorem growthBound_of_loss (loss : LossBounds q) : GrowthBound q := by
  intro n _ j _
  exact Averaging.descend loss n j

theorem growthBound : GrowthBound q := growthBound_of_loss lossBounds

namespace Averaging

omit [Fintype E] in
theorem quality_points (U : Rank E) (X : Set E) : Quality U 1 (Points U X) :=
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

theorem flat_density (bound : GrowthAt n q 1 c) {U : Rank E} {X : Set E}
    (excluded : Avoids n q U.rk) (flat : Flat U X) :
    pts U X ≤ ((q+2)^1 + flatCost q 2 * c) * rk U X := by
  by_cases pos : 0 < pts U X
  · obtain ⟨D,rep⟩ := simplifies U
    have level := quality_points U X
    obtain ⟨e,⟨hd,hx⟩,le⟩ := pick pos flat rep
      (upper excluded lossBounds rep level.1 (bound U _ excluded level))
    have preserve : Flat (center U {e}) X := by
      rw [Flat,hull_center,Set.union_singleton,Set.insert_eq_of_mem hx]
      exact flat
    have subset : reduceAt U (Points U X) e ⊆ Points (center U {e}) X := by
      intro P hp
      obtain ⟨f,r⟩ := (level.reduced e).1 _ hp
      refine ⟨f,r,?_⟩
      obtain ⟨R,⟨hr,_⟩,rfl⟩ := hp
      exact hull_mono _ (hr.2.2.trans (show hull U X = X from flat).subset)
    have small := flat_density bound (excluded.pin {e}) preserve
    have dim := pin_rank U {e} X
    rw [rank_one_iff.mpr (rep_live rep hd),Set.union_singleton,Set.insert_eq_of_mem hx] at dim
    have count := (Set.ncard_le_ncard subset).trans small
    rw [← dim,mul_add,mul_one,add_comm]
    exact le.trans (Nat.add_le_add le_rfl count)
  exact (Nat.eq_zero_of_not_pos pos).trans_le (Nat.zero_le _)
termination_by U.rk Set.univ
decreasing_by exact small_pin U (rep_live rep hd)

end Averaging

theorem density : Density q := by
  intro n hn
  obtain ⟨c,bound⟩ := growthBound (q := q) n hn 1 le_rfl
  refine ⟨(q+2)^1 + flatCost q 2 * c, by simp; omega,?_⟩
  intro E _ U excluded F
  have h := Averaging.flat_density (n := n) (c := c) bound excluded (flat_hull U F)
  rw [rank_hull] at h
  exact (pts_mono U (sub_hull U F)).trans h

theorem linear_size {t q : ℕ} (ht : 1 ≤ t) : LinearSize t q := by
  obtain ⟨a,pos,bound⟩ := density (q := q) t ht
  refine ⟨a,pos,?_⟩
  intro E _ M h simple
  have f : Flat M Set.univ := Set.eq_univ_of_forall fun i ↦ sub_hull M _ (Set.mem_univ i)
  have eq := reps_in_flat simple.all f
  rw [Set.inter_self,Set.ncard_univ,Nat.card_eq_fintype_card] at eq
  exact eq.trans_le (bound M h.1 Set.univ)

end Strand

end GroupOptimization.GeneralDeltaIP.Paper.S3
