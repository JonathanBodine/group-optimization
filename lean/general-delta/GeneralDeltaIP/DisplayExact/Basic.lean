import GeneralDeltaChallenges.BasePricing
import GeneralDeltaIP.RegularPricing.Modulus
import GeneralDeltaIP.RegularPricing.Uniform

/-! # Exact gains on a displayed equation space

Use the same modulus as in regular pricing. Only the factor solver
needs the display. Changing the modulus preserves its input data.
-/

namespace GroupOptimization.GeneralDeltaIP.Gain

open GroupSFM.Machine TrimodularIP.Margin

private theorem SplitData.tuned {E : Encoding} {D R M g B d : ℕ} {J : Task}
    (h : SplitData E D R M g B d J) (hB : 0 < B) (hd : 0 < d) :
    let K := J.tune B d
    K.Good R M ∧ K.r ≤ R ∧ 0 < K.S ∧ K.S ≤ modulus R g B d ∧ Displayed E D g K := by
  refine ⟨⟨h.rank,h.entry,h.target,?_⟩,h.rank,?_,?_,
    ⟨h.full,h.cap,h.order,h.display⟩⟩
  · change J.fiber.ThresholdAt (modulus J.r J.L.m B d)
    rw [← J.order_eq]
    rcases Nat.eq_zero_or_pos J.r with hr | hr
    · have zero {n m r : ℕ} {G : Type} [AddCommGroup G] (P : Fiber n m r G) (S : ℕ)
          (hr : r = 0) : P.ThresholdAt S := by
        subst r
        exact P.no_gains S
      exact zero _ _ hr
    exact threshold J.fiber B d hB hd hr h.split h.lattice
  · have ha : 0 < J.L.m := J.order_eq ▸ Fintype.card_pos (α := J.L.G)
    exact Nat.mul_pos (Nat.mul_pos (by decide) (Nat.succ_pos _)) (period_pos ha hB d)
  · have hk := Nat.mul_le_mul_right B h.order
    exact Nat.mul_le_mul (Nat.mul_le_mul_left 4 (Nat.succ_le_succ h.rank))
      (Nat.mul_le_mul (Nat.mul_le_mul_right _ (Nat.mul_le_mul hk
        (Nat.factorial_le hk))) (Nat.factorial_le h.order))

theorem displayExactOfFactor : DisplayFactor → DisplayExact := by
  intro factor E D base R M g B d hB hd
  apply uniformExact_of_families
  intro Ω J good
  let K := fun i ↦ (J i).tune B d
  have tuned := fun i ↦ (good i).tuned hB hd
  have price := factor E D base K R (modulus R g B d) g fun i ↦ (tuned i).2
  obtain ⟨q,d₁,e₁,run⟩ := exactPricing K R M (fun i ↦ (tuned i).1) price
  let X := Σ i, Box (J i).n × (Fin (J i).n → ℤ)
  let src := fun i : X ↦ (J i.1).query i.2.1 i.2.2
  have arg : Binary src src := Binary.arg _ _
  have code := Task.tuneCode (K := fun i : X ↦ J i.1) R g B d
    (fun i ↦ (good i.1).rank) (fun i ↦ (good i.1).order) arg.fst
  have call : Procedure (fun i : X ↦ (K i.1).query i.2.1 i.2.2)
      (fun i ↦ (J i.1).optimal i.2.1 i.2.2) :=
    ⟨q,d₁,e₁,fun i ↦ run _ _ _⟩
  obtain ⟨p,s,t,solve⟩ := call.pre (code.pair arg.snd)
  exact ⟨p,s,t,fun i I c ↦ solve ⟨i,I,c⟩⟩

end GroupOptimization.GeneralDeltaIP.Gain
