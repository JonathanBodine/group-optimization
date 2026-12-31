import GeneralDeltaChallenges.PartnersMark
import GeneralDeltaIP.RolesLines.Results
import GeneralDeltaIP.SampleWitness.Results

/-! # Witnesses for unboundedly many paired differences -/

namespace GroupOptimization.GeneralDeltaIP.Partners

open Sample Roles PairDual

theorem manyDifferencesOf (mk : Marked) : ManyDifferences := by
  intro h k M large
  let p := fun z : Mark h k × Mark h k ↦
    diff M z.1.world z.1.i z.1.bit z.1.j ≠ diff M z.2.world z.2.i z.2.bit z.1.j
  have rich : many (fun z ↦ apart z.1 z.2 ∧ p z) := by
    intro n
    obtain ⟨F, big⟩ := large (2^n)
    let D := fun r ↦ row F.data r + row F.data ((M F).mate r)
    obtain ⟨f, g, rows, cols, sep⟩ := distinguish D n big.le
    let mark : Fin n → Mark h k := fun i ↦
      ⟨F, (f i).1.val, (f i).2, (g i).val, by omega, by omega⟩
    refine ⟨mark, ?_⟩
    intro i j lt
    refine ⟨⟨rfl, ?_⟩, ?_⟩
    · intro bit
      constructor
      · intro eq
        apply lt.ne
        apply rows
        apply congrArg D
        exact Prod.ext (Fin.ext (Int.ofNat_inj.mp eq)) bit
      · intro eq
        exact lt.ne (cols (Fin.ext (Int.ofNat_inj.mp eq)))
    · have pos (l : Fin n) : site F ((f l).1.val : ℤ) = (f l).1 := by
        apply Fin.ext
        exact Int.ofNat_inj.mp (site_val F _ (by omega) (by omega))
      have col : link F ((g i).val : ℤ) = g i := by
        apply Fin.ext
        exact Int.ofNat_inj.mp (link_val F _ (by omega) (by omega))
      simp only [p, mark, diff, pos, col, Prod.mk.eta]
      exact sep i j lt
  obtain ⟨A, i, c, b, world, idx, col, bit, pairs⟩ := mk p rich
  refine ⟨Mark h k, A, i, b, c, ?_⟩
  filter_upwards [both A.G bit, pairs] with z bits different
  rw [world, idx, col]
  unfold p at different
  rw [bits.1, bits.2] at different
  exact different

end GroupOptimization.GeneralDeltaIP.Partners
