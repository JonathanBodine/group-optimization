import GeneralDeltaChallenges.ScaleHit
import GroupOptimization.Local.Scale

/-! # Reward amplification after two rounds of deletions

The scale from the real-valued transversal theorem is attained on a member
of its minimizing deletion, so the scale of a rational reward is rational.
-/

namespace GroupOptimization.GeneralDeltaIP.PolyHit

open Finset GroupOptimization.Positive GroupOptimization.Positive.Local

variable {V : Type} [DecidableEq V] {L : Finset (Finset V)} {F : Finset V → ℚ}

@[simp] theorem mem_delete {S P : Finset V} :
    S ∈ delete L P ↔ S ∈ L ∧ Disjoint S P := mem_filter

theorem Reward.restrict (h : Reward L F) (P : Finset V) : Reward (delete L P) F where
  empty := mem_delete.mpr ⟨h.empty, by simp⟩
  union _ _ hx hy := by
    obtain ⟨hX, dx⟩ := mem_delete.mp hx
    obtain ⟨hY, dy⟩ := mem_delete.mp hy
    exact mem_delete.mpr ⟨h.union hX hY, disjoint_union_left.mpr ⟨dx, dy⟩⟩
  inter _ _ hx hy := mem_delete.mpr ⟨h.inter (mem_delete.mp hx).1 (mem_delete.mp hy).1,
    Disjoint.mono_left inter_subset_left (mem_delete.mp hx).2⟩
  zero := h.zero
  sup _ _ hx hy := h.sup (mem_delete.mp hx).1 (mem_delete.mp hy).1

theorem Reward.charged (h : Reward L F) {c : ℚ} (hc : 0 ≤ c) : Reward L (charge F c) where
  empty := h.empty
  union := h.union
  inter := h.inter
  zero := by simp [charge]
  sup X Y hx hy := by
    by_cases ex : X = ∅
    · simp [ex]
    by_cases ey : Y = ∅
    · simp [ey, add_comm]
    have eu : X ∪ Y ≠ ∅ := fun he ↦ ex (union_eq_empty.mp he).1
    have hs := h.sup hx hy
    simp only [charge, ex, ey, eu, ↓reduceIte]
    split
    · next hi =>
        rw [hi, h.zero] at hs
        linarith
    · linarith

omit [DecidableEq V] in
theorem Large.mono {a b : ℕ} (h : Large L F b) (hab : a ≤ b) : Large L F a :=
  fun Z hz ↦ h Z (hz.trans_le hab)

theorem Large.restrict {a b : ℕ} (h : Large L F b) {P : Finset V}
    (hp : a + P.card ≤ b) : Large (delete L P) F a := by
  intro Q hq
  obtain ⟨X, hx, hd, hf⟩ := h (Q ∪ P) ((card_union_le Q P).trans_lt (by omega))
  obtain ⟨dq, dp⟩ := disjoint_union_right.mp hd
  exact ⟨X, mem_delete.mpr ⟨hx, dp⟩, dq, hf⟩

private theorem hard_cast {a : ℕ} (ha : 0 < a) (P : Finset V) :
    Hard (avoid (minima L (fun S ↦ (F S : ℝ))) P) (a - 1) ↔ Large (delete L P) F a := by
  rw [hard_iff_positive]
  constructor
  · intro h Q hq
    obtain ⟨X, hx, hf, hd⟩ := h Q (by omega)
    exact ⟨X, hx, hd, by exact_mod_cast hf⟩
  intro h Q hq
  obtain ⟨X, hx, hd, hf⟩ := h Q (by omega)
  exact ⟨X, hx, by exact_mod_cast hf, hd⟩

theorem scaleHit : ScaleHit := by
  intro V _ _ L F e u r h he hl
  unfold scaleSize at hl
  have he' : e ≤ (u + 1) * e := by rw [Nat.succ_mul]; omega
  let G := fun X ↦ (F X : ℝ)
  have hG : RewardSupermodular L G := by
    intro X Y hx hy
    dsimp only [G]
    exact_mod_cast h.sup hx hy
  have h0 : G ∅ = 0 := by simp [G, h.zero]
  have hard : Hard (minima L G) (e - 1) := by
    have hdel : Large (delete L ∅) F e := hl.restrict (by simp; omega)
    simpa [avoid, G] using (hard_cast he ∅).mpr hdel
  obtain ⟨R, hr⟩ := exists_scale h.empty hard
  obtain ⟨Z, hz, bound⟩ := hr.attained
  obtain ⟨A, ha, hA⟩ := hr.lower Z hz
  have eq : (F A : ℝ) = R := (bound A ha).antisymm hA
  have pos : 0 < F A := by exact_mod_cast eq.symm ▸ hr.pos
  refine ⟨Z, F A, pos, h.restrict Z, (hard_cast he Z).mp hz, ?_, ?_⟩
  · intro S hs
    have hs' : (F S : ℝ) ≤ F A := (bound S hs).trans_eq eq.symm
    exact_mod_cast hs'
  intro P hp
  refine ⟨(h.restrict P).charged (mul_nonneg (Nat.cast_nonneg _) pos.le), ?_⟩
  intro Q hq
  have hdel : Large (delete L (P ∪ Q)) F ((u + 1) * e) :=
    hl.restrict (by have := card_union_le P Q; omega)
  obtain ⟨X, hx, hh⟩ := hr.high ⟨h.union, h.inter⟩ h.empty hG h0 he (k := u+1)
    ((hard_cast (by omega : 0 < (u+1)*e) (P ∪ Q)).mpr hdel)
  obtain ⟨hxL, hd⟩ := mem_avoid.mp hx
  obtain ⟨dp, dq⟩ := disjoint_union_right.mp hd
  have gt : (u : ℚ) * F A < F X := by
    rw [← eq] at hh
    have lb : ((u : ℚ) + 1) * F A ≤ F X := by
      dsimp only [G] at hh
      exact_mod_cast hh
    linarith
  have ne : X ≠ ∅ := by
    intro heq
    rw [heq, h.zero] at gt
    exact gt.not_ge (mul_nonneg (Nat.cast_nonneg _) pos.le)
  exact ⟨X, mem_delete.mpr ⟨hxL, dp⟩, dq, by simpa [charge, ne] using sub_pos.mpr gt⟩

end GroupOptimization.GeneralDeltaIP.PolyHit
