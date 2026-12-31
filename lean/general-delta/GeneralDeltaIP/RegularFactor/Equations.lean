import GeneralDeltaChallenges.FactorTable
import GeneralDeltaIP.PriceLP.Encoding

/-! # The equation instance for relaxed gain pricing

The augmented table enforces the gain congruence. Both sides of the
original box stay finite, including coordinates pinned to one.
-/

noncomputable section
namespace GroupOptimization.GeneralDeltaIP.Gain.RegularFactor

open Matrix IP GroupSFM GroupSFM.Machine GroupConstrainedIP

variable (J : Task) (I : Box J.n) (b : Fin J.n → ℤ) (L : Labelling.{0} J.n)

def equations : Center.Data :=
  ⟨J.h, J.n, L, ⟨J.T, J.f, fun j ↦ some (I.lower j), fun j ↦ some (I.upper j)⟩,
    PriceLP.rhs b⟩

theorem feasible (h : J.Extends L) (x : Fin J.n → ℤ) :
    (equations J I b L).problem.Feasible x ↔ J.fiber.Relaxed I J.S x := by
  change (J.T *ᵥ x = J.f ∧ Within (fun j ↦ some (I.lower j)) (fun j ↦ some (I.upper j)) x) ∧
    label L.γ x = L.r ↔ _
  rw [h.2]
  constructor
  · rintro ⟨⟨he,hl,hu⟩,ht⟩
    exact ⟨fun j ↦ ⟨hl j _ rfl,hu j _ rfl⟩,he,ht⟩
  rintro ⟨hx,he,ht⟩
  refine ⟨⟨he,?_,?_⟩,ht⟩
  · exact fun j _ e ↦ (Option.some.inj e) ▸ (hx j).1
  exact fun j _ e ↦ (Option.some.inj e) ▸ (hx j).2

private theorem objective (x : Fin J.n → ℤ) :
    evaluate (equations J I b L).problem.c x = ((b ⬝ᵥ x : ℤ) : ℚ) := by
  change evaluate (PriceLP.rhs b).val x = _
  simp [evaluate, PriceLP.rhs, Fractions.val, dotProduct, zsmul_eq_mul, mul_comm]

private theorem bounded {d : Fin J.n → ℤ}
    (h : (equations J I b L).problem.Recession d) : d = 0 := by
  funext j
  exact le_antisymm (h.2.2 j _ rfl) (h.2.1 j _ rfl)

/-- A feasible answer carries one extra flag from the equation solver.
The flag is necessarily false because each recession direction is zero. -/
theorem decode (h : J.Extends L) {out : Value}
    (ok : ∃ z, out = Value.ipAnswer z ∧ (equations J I b L).problem.Correct z) :
    ∃ (tag : Bool) (v : Value),
      out = .pair (.bit tag) (if tag then .pair (.bit false) v else v) ∧
      J.relaxed I b (.pair (.bit tag) v) := by
  obtain ⟨z,rfl,hz⟩ := ok
  cases z with
  | infeasible =>
    exact ⟨false,.bit false,rfl,Or.inl ⟨rfl, fun ⟨x,hx⟩ ↦
      hz x ((feasible J I b L h x).mpr hx)⟩⟩
  | optimal x =>
    refine ⟨true,.integerVector x,rfl,Or.inr ⟨x,rfl,(feasible J I b L h x).mp hz.1,?_⟩⟩
    intro y hy
    have le := hz.2 y ((feasible J I b L h y).mpr hy)
    have hc := (objective J I b L x).symm.trans_le (le.trans_eq (objective J I b L y))
    exact_mod_cast hc
  | unbounded x d =>
    have hd := bounded J I b L hz.2.1.1
    have hc := (objective J I b L d).symm.trans_lt hz.2.2
    rw [hd, dotProduct_zero, Int.cast_zero] at hc
    exact (lt_irrefl _ hc).elim

end GroupOptimization.GeneralDeltaIP.Gain.RegularFactor
