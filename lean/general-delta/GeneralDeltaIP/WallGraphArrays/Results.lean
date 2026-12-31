import GeneralDeltaChallenges.WallGraphSelect

/-! # Two consecutive arrays of test walls with a common horizontal spacing -/

namespace GroupOptimization.GeneralDeltaIP.WallGraph

/-- Even stride keeps every translation parity-preserving. The second array
uses the next block of row positions in the same progression. -/
theorem twoArrays : TwoArrays := by
  intro p g d high odd
  let s := g+d+14
  let w := 2*(g+d+12)
  let l := 2+2*(s*(2*p))
  refine ⟨l, ?_⟩
  intro h t pos space
  let axis (k : Fin 2) (i : Fin p) := t+2+2*(s*(k.val*p+i.val))
  have lineup (k : Fin 2) : Lineup (axis k) w := by
    constructor
    · intro i j lt
      have le := Nat.mul_le_mul_left s
        (show k.val*p+i.val+1 ≤ k.val*p+j.val by omega)
      rw [Nat.mul_succ] at le
      unfold axis w
      dsimp [s] at le ⊢
      omega
    intro i j next
    unfold axis w
    rw [← next, ← Nat.add_assoc (k.val*p) i.val, Nat.mul_succ]
    dsimp [s]
    omega
  have cover (k : Fin 2) (i : Fin p) :
      t+2 ≤ axis k i ∧ axis k i + w + 4 ≤ t + l := by
    have offset : k.val*p ≤ p := by
      have le := Nat.mul_le_mul_right p (show k.val ≤ 1 by omega)
      simpa only [one_mul] using le
    have le := Nat.mul_le_mul_left s (show k.val*p+i.val+1 ≤ 2*p by omega)
    rw [Nat.mul_succ] at le
    unfold axis w l
    dsimp [s] at le ⊢
    omega
  refine ⟨w, axis 0, axis, ?_, ?_⟩
  · intro k
    refine ⟨lineup 0, lineup k, ?_, ?_, ?_⟩
    · intro r c
      obtain ⟨xl, xr⟩ := cover 0 c
      obtain ⟨yt, yb⟩ := cover k r
      refine ⟨⟨by omega, by omega, by omega, by omega, by unfold w; omega⟩,
        le_rfl, le_rfl, ?_, ?_, ?_, high, odd⟩
      · unfold w
        omega
      · unfold w
        omega
      unfold axis
      omega
    · intro c
      have := cover 0 c
      omega
    intro r
    have := cover k r
    omega
  intro i j
  have le := Nat.mul_le_mul_left s (show i.val + 1 ≤ p+j.val by omega)
  rw [Nat.mul_succ] at le
  simp only [axis, Fin.val_zero, Fin.val_one, zero_mul, one_mul, zero_add, w]
  dsimp [s] at le ⊢
  omega

end GroupOptimization.GeneralDeltaIP.WallGraph
