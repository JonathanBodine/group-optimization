import GeneralDeltaIP.CutEquivalence.Primitive

/-! # Recursing on the positive gain multiplier

The two parts after a proper cut have strictly smaller positive
multipliers. Both lie in the signed box of the parent word, so the
coordinate sign conditions survive concatenation of the two lists.
-/

namespace GroupOptimization.GeneralDeltaIP.Gain

open Matrix

variable {N h r B : ℕ} {T : Matrix (Fin h) (Fin N) ℤ} {W : Matrix (Fin r) (Fin N) ℤ}

namespace CutEquivalence

private theorem inherit_sign {u a b : ℤ} (box : min 0 u ≤ a ∧ a ≤ max 0 u)
    (hs : (0 ≤ a → 0 ≤ b) ∧ (a ≤ 0 → b ≤ 0)) :
    (0 ≤ u → 0 ≤ b) ∧ (u ≤ 0 → b ≤ 0) :=
  ⟨fun _ ↦ hs.1 (by omega),fun _ ↦ hs.2 (by omega)⟩

theorem decompose (cut : ProperCuts T W B) {p q : Fin r → ℤ} (primitive : q ⬝ᵥ p = 1)
    (n : ℕ) (u : Fin N → ℤ) (hn : 0 < n) (hu : T *ᵥ u = 0)
    (gain : W *ᵥ u = (n : ℤ) • p) :
    ∃ (k : ℕ) (v : Fin k → Fin N → ℤ) (w : Fin k → ℕ), ∑ i, v i = u ∧
      ∀ i, T *ᵥ v i = 0 ∧ W *ᵥ v i = (w i : ℤ) • p ∧
        (1 ≤ w i ∧ w i ≤ B) ∧
        ∀ j, (0 ≤ u j → 0 ≤ v i j) ∧ (u j ≤ 0 → v i j ≤ 0) := by
  induction n using Nat.strong_induction_on generalizing u with
  | ind n ih =>
    rcases le_or_gt n B with small|large
    · exact ⟨1,fun _ ↦ u,fun _ ↦ n,by simp,fun _ ↦ ⟨hu,gain,⟨hn,small⟩,fun _ ↦ ⟨id,id⟩⟩⟩
    obtain ⟨a,j,hj,hjn,ha,ga,box⟩ := cut u p q n hu primitive gain large
    have ht : T *ᵥ (u-a) = 0 := by rw [mulVec_sub,hu,ha,sub_zero]
    have hg : W *ᵥ (u-a) = ((n-j : ℕ) : ℤ) • p := by
      rw [mulVec_sub,gain,ga,Nat.cast_sub hjn.le,sub_smul]
    obtain ⟨k,v,w,hv,vok⟩ := ih j hjn a hj ha ga
    obtain ⟨l,y,z,hy,yok⟩ := ih (n-j) (by omega) (u-a) (by omega) ht hg
    refine ⟨k+l,Fin.append v y,Fin.append w z,?_,?_⟩
    · simp only [Fin.sum_univ_add,Fin.append_left,Fin.append_right,hv,hy,add_sub_cancel]
    intro i
    cases i using Fin.addCases with
    | left i =>
      simp only [Fin.append_left]
      obtain ⟨ht',hg',hb,hs⟩ := vok i
      exact ⟨ht',hg',hb,fun t ↦ inherit_sign (box t) (hs t)⟩
    | right i =>
      simp only [Fin.append_right]
      obtain ⟨ht',hg',hb,hs⟩ := yok i
      refine ⟨ht',hg',hb,fun t ↦ inherit_sign ?_ (hs t)⟩
      have := box t
      rw [Pi.sub_apply]
      omega

end CutEquivalence

theorem ProperCuts.splits (cut : ProperCuts T W B) : Splits T W B := by
  intro u hu hne
  obtain ⟨p,q,n,hn,hq,hg⟩ := primitive_gain (W *ᵥ u) hne
  obtain ⟨k,v,w,hs,hv⟩ := CutEquivalence.decompose cut hq n u hn hu hg
  exact ⟨p,q,k,v,w,hq,hs,hv⟩

end GroupOptimization.GeneralDeltaIP.Gain
