import TrimodularChallenges.Main

/-! # The three mathematical outcomes in Theorem 1.1 -/

namespace GroupOptimization.TrimodularIP.Instance

open Matrix IP Polyhedra

variable {I : Instance} {a : Answer I.n}

/-- A nonnegative integer step along the certified ray beats any rational bound. -/
theorem Correct.ray {x d : Vec ℤ I.n} (h : I.Correct (.unbounded x d)) (B : ℚ) :
    ∃ k : ℕ, I.A *ᵥ (x + (k : ℤ) • d) ≤ I.b ∧
      B < evaluate I.c.val (x + (k : ℤ) • d) := by
  obtain ⟨hx,hd,hgain⟩ := h
  obtain ⟨k,hk⟩ := exists_nat_gt ((B - evaluate I.c.val x) / evaluate I.c.val d)
  refine ⟨k, ?_, ?_⟩
  · rw [mulVec_add, mulVec_smul]
    intro i
    exact (add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos
      (Int.natCast_nonneg k) (hd i))).trans (hx i)
  · have he : evaluate I.c.val (x + (k : ℤ) • d) =
        evaluate I.c.val x + (k : ℚ) * evaluate I.c.val d := by
      simp [evaluate, add_mul, Finset.sum_add_distrib, Finset.mul_sum, mul_assoc]
    rw [he, add_comm]
    exact sub_lt_iff_lt_add.mp ((div_lt_iff₀ hgain).mp hk)

theorem Correct.infeasible_iff (h : I.Correct a) :
    a = .infeasible ↔ ¬ ∃ x : Vec ℤ I.n, I.A *ᵥ x ≤ I.b := by
  cases a with
  | infeasible => exact ⟨fun _ ⟨x,hx⟩ ↦ h x hx, fun _ ↦ rfl⟩
  | optimal x => exact ⟨by simp, fun hn ↦ (hn ⟨x,h.1⟩).elim⟩
  | unbounded x d => exact ⟨by simp, fun hn ↦ (hn ⟨x,h.1⟩).elim⟩

theorem Correct.unbounded_iff (h : I.Correct a) :
    (∃ x d, a = .unbounded x d) ↔
      ∀ B : ℚ, ∃ y : Vec ℤ I.n, I.A *ᵥ y ≤ I.b ∧ B < evaluate I.c.val y := by
  constructor
  · rintro ⟨x,d,rfl⟩ B
    obtain ⟨k,hk⟩ := h.ray B
    exact ⟨_,hk⟩
  intro hu
  cases a with
  | infeasible =>
    obtain ⟨y,hy,_⟩ := hu 0
    exact (h y hy).elim
  | optimal x =>
    obtain ⟨y,hy,hlt⟩ := hu (evaluate I.c.val x)
    exact (hlt.not_ge (h.2 y hy)).elim
  | unbounded x d => exact ⟨x,d,rfl⟩

theorem Correct.optimal_iff (h : I.Correct a) :
    (∃ x, a = .optimal x) ↔
      (∃ x : Vec ℤ I.n, I.A *ᵥ x ≤ I.b) ∧
      ∃ B : ℚ, ∀ y : Vec ℤ I.n, I.A *ᵥ y ≤ I.b → evaluate I.c.val y ≤ B := by
  constructor
  · rintro ⟨x,rfl⟩
    exact ⟨⟨x,h.1⟩,evaluate I.c.val x,h.2⟩
  rintro ⟨hf,B,hB⟩
  cases a with
  | infeasible => exact ((h.infeasible_iff.mp rfl) hf).elim
  | optimal x => exact ⟨x,rfl⟩
  | unbounded x d =>
    obtain ⟨y,hy,hlt⟩ := h.unbounded_iff.mp ⟨x,d,rfl⟩ B
    exact (hlt.not_ge (hB y hy)).elim

end GroupOptimization.TrimodularIP.Instance
