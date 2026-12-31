import GeneralDeltaChallenges.RepairDual
import GeneralDeltaIP.RepairQuotient.Results
import GeneralDeltaIP.TableRecovery.Results

/-! # Coefficients and matching modulo constant potentials -/

namespace GroupOptimization.GeneralDeltaIP.PairRepair

open Binary Relations

theorem coeffBasics : CoeffBasics := by
  intro E M _ _ T S
  refine ⟨?_, ?_, ?_⟩
  · rintro _ ⟨x, hx, rfl⟩ i hit
    exact by_contra fun off ↦ hit ((mem_cut.mp hx).2 _ ⟨i, off, rfl⟩)
  · intro shift x hx
    unfold translation at shift
    simpa [dotProduct, Fintype.sum_sum_type] using mem_dual.mp hx.1 _ shift
  intro free
  have inj : Faithful (dual T) := by
    apply (PotentialTable.faithful_iff_full _).mpr
    rw [dual_dual]
    exact free
  exact fun _ hx _ hy eq ↦ inj hx.1 hy.1 eq

theorem gapMatch : GapMatch := by
  intro E M J _ _ T R p d first last gap shift
  ext z
  rw [matchSpec, matchSpec]
  constructor
  · rintro ⟨_, ⟨x, hx, rfl⟩, _, ⟨y, hy, rfl⟩, eq, out⟩
    rw [last, last] at eq
    obtain ⟨c, constant⟩ := gap (marks E M x - marks E M y) (by rw [map_sub, eq, sub_self])
    let t := Sum.elim (0 : Bits E) (1 : Bits M)
    have zero : phys E M t = 0 := rfl
    have delta : marks E M x - marks E M y = c • marks E M t := by
      funext i
      rw [Pi.smul_apply]
      change _ = c * (1 : ZMod 2)
      rw [mul_one]
      exact constant i
    refine ⟨x - c • t, T.sub_mem hx (T.smul_mem c shift), y, hy, ?_, ?_⟩
    · rw [map_sub, map_smul, ← delta, sub_sub_cancel]
    rw [map_sub, map_smul, zero, smul_zero, sub_zero, out, first, first]
  rintro ⟨x, hx, y, hy, eq, out⟩
  refine ⟨p x, ⟨x, hx, rfl⟩, p y, ⟨y, hy, rfl⟩, ?_, ?_⟩
  · rw [last, last, eq]
  rw [first, first, out]

end GroupOptimization.GeneralDeltaIP.PairRepair
