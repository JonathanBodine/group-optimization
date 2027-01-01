import GeneralDeltaChallenges.Paper1Pricing
import GeneralDeltaIP.Cutting.Objective

/-! # The persistent list and least-modulus invariant in Section 8.3 -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Paper.S1.Slice

open Matrix Finset GroupSFM GroupSFM.Machine GroupConstrainedIP
open scoped Classical

variable {I : Slice} {m M : ℕ} {xs : List I.Point} {qs : List I.Query} {p : I.Quote}

theorem exact_relaxed {y : I.Point} (h : I.exact y) (m : ℕ) : I.Xm m y :=
  ⟨h.1, 0, by simp [h.2]⟩

theorem exact_price {y : I.Point} (h : I.exact y) (q : Fin (I.J.r + 1) → ℚ) :
    I.affine q y = q 0 := by simp [affine,dev,h.2]

theorem below {y : I.Point} (h : I.exact y) {q : Fin (I.J.r + 1) → ℚ}
    (s : I.supports m q) : (I.profit y : ℚ) ≤ q 0 :=
  (s _ (exact_relaxed h m)).trans_eq (exact_price h _)

def limit (I : Slice) (p : I.Quote) : ℤ :=
  p.num 0 - (fun j ↦ p.num j.succ) ⬝ᵥ I.J.t - p.den * I.b

theorem objective_eq (p : I.Quote) (x : I.Point) :
    I.objective p ⬝ᵥ x = p.den * (I.c ⬝ᵥ x) - (fun j ↦ p.num j.succ) ⬝ᵥ (I.J.W *ᵥ x) := by
  rw [objective, sub_dotProduct, smul_dotProduct, smul_eq_mul, mulVec_transpose,
    dotProduct_mulVec]

theorem cut (p : I.Quote) (y : I.Point) :
    (I.profit y : ℚ) ≤ I.affine p.val y ↔ I.objective p ⬝ᵥ y ≤ I.limit p := by
  have hd : (0 : ℚ) < p.den := by exact_mod_cast p.pos
  have e : (p.den : ℚ) * I.affine p.val y =
      (p.num 0 : ℚ) + (((fun j ↦ p.num j.succ) ⬝ᵥ I.dev y : ℤ) : ℚ) := by
    unfold affine dotProduct
    rw [mul_add, Gain.Price.val, mul_div_cancel₀ _ hd.ne', Finset.mul_sum, Int.cast_sum]
    exact congrArg _ (sum_congr rfl fun i _ ↦ by
      rw [Gain.Price.val, ← mul_assoc, mul_div_cancel₀ _ hd.ne', Int.cast_mul])
  rw [← mul_le_mul_iff_right₀ hd, e, dev, dotProduct_sub, objective_eq, profit, limit]
  norm_cast
  rw [mul_add]
  omega

def best (I : Slice) (y : I.Point) : Prop :=
  I.X y ∧ ∀ x, I.X x → I.J.W *ᵥ x = I.J.W *ᵥ y → I.profit x ≤ I.profit y

theorem best_of_max {y : I.Point} (h : I.maximizes m p (some y)) : I.best y := by
  refine ⟨h.1.1, fun x hx e ↦ ?_⟩
  have hc := h.1.2
  have he := h.2 x ⟨hx, by unfold congruent; rw [e]; exact hc⟩
  rw [objective_eq, objective_eq, e, sub_le_sub_iff_right, mul_le_mul_iff_right₀ p.pos] at he
  exact add_le_add_right he _

structure Good (I : Slice) (m : ℕ) (xs : List I.Point) (qs : List I.Query) : Prop where
  pos : 1 ≤ m
  least : ∀ j, 1 ≤ j → j < m → ¬ I.admits j
  stored : ∀ y ∈ xs, I.best y
  distinct : (xs.map (I.J.W *ᵥ ·)).Nodup
  count : qs.length + 1 = xs.length + m

theorem good (h : I.Prefix m xs qs) : I.Good m xs qs := by
  induction h with
  | start => exact ⟨le_rfl, by intros; omega, by simp, by simp, rfl⟩
  | @add m xs qs q y _ h e hv ih =>
    have ht := h.2.2
    rw [e] at ht
    refine ⟨ih.pos, ih.least, List.forall_mem_cons.mpr ⟨best_of_max ht, ih.stored⟩,
      List.nodup_cons.mpr ⟨?_, ih.distinct⟩, by have := ih.count; simp only [List.length_cons]; omega⟩
    intro hm
    obtain ⟨x,hx,he⟩ := List.mem_map.mp hm
    have hc := h.2.1.1.2 x hx (by unfold congruent; rw [he]; exact ht.1.2)
    have hle := (ih.stored x hx).2 _ ht.1.1 he.symm
    have ea : I.affine q.p.val x = I.affine q.p.val y := by simp [affine,dev,he]
    exact hv.not_ge ((show (I.profit y : ℚ) ≤ I.profit x by exact_mod_cast hle).trans
      (hc.trans_eq ea))
  | @next m xs qs q _ _ _ h ih =>
    refine ⟨by omega, fun j hj hlt ↦ ?_, ih.stored, ih.distinct,
      by have := ih.count; simp only [List.length_cons]; omega⟩
    by_cases e : j = m
    · exact e.symm ▸ h
    exact ih.least j hj (by omega)

theorem queries_le (h : I.Prefix m xs qs) : qs.length + 1 ≤ I.sites.card + m := by
  have a := good h
  rw [a.count]
  apply Nat.add_le_add_right
  let ys := xs.map (I.J.W *ᵥ ·)
  have e : ys.toFinset.card = xs.length := by
    rw [List.toFinset_card_of_nodup a.distinct, List.length_map]
  rw [← e]
  apply Finset.card_le_card
  intro z hz
  obtain ⟨y,hy,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hz)
  have hy' := (a.stored y hy).1
  exact mem_image.mpr ⟨y,mem_filter.mpr ⟨Finset.mem_Icc.mpr hy'.1,hy'⟩,rfl⟩


theorem no_earlier (h : I.Prefix m xs qs) {k : ℕ} (hk : 1 ≤ k) (a : I.admits k) :
    m ≤ k := le_of_not_gt fun e ↦ (good h).least k hk e a

theorem tight_equal (h : I.Prefix m xs qs) (hp : ∀ y, I.X y → 0 < I.profit y)
    (min : I.minimal m xs p) (s : I.supports m p.val) (a : I.admits m) :
    ∃ y, I.tight (p.val 0) y := by
  obtain ⟨q,hq,y,hy⟩ := a
  have h0 : 0 ≤ q 0 := by
    cases y with
    | none => exact hy.1.ge
    | some y =>
      rw [hy.2.1]
      exact_mod_cast (hp y hy.1.1).le
  have he := min.2 q ⟨h0,fun w hw hc ↦ hq w ⟨((good h).stored w hw).1,hc⟩⟩
  have he' : q 0 ≤ p.val 0 := by
    cases y with
    | none => exact hy.1.trans_le min.1.1
    | some y => exact hy.2.1.trans_le (below hy.1 s)
  exact ⟨y, (le_antisymm he he').symm ▸ hy⟩

theorem supported {ans : Option I.Point} (h : I.maximizes m p ans)
    (h' : ∀ y, ans = some y → I.objective p ⬝ᵥ y ≤ I.limit p) : I.supports m p.val := by
  intro y hy
  cases ans with
  | none => exact (h ⟨y,hy⟩).elim
  | some x => exact (cut p y).mpr ((h.2 y hy).trans (h' x rfl))

theorem optimum {z : ℚ} {y : I.Point} (hy : I.exact y)
    (h : I.supports m p.val) (he : p.val 0 = z) (hz : z = (I.profit y : ℚ)) :
    I.tight z (some y) := by
  refine ⟨hy,hz,fun w hw ↦ ?_⟩
  exact_mod_cast (below hw h).trans_eq (he.trans hz)
end GroupOptimization.GeneralDeltaIP.Paper.S1.Slice
