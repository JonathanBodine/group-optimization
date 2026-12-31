import GeneralDeltaChallenges.FlowEqualityTest
import GeneralDeltaIP.FlowEquality.WickBasic

/-! # Recovering the two reciprocal scales from quadruple tests -/

namespace GroupOptimization.GeneralDeltaIP.Flow.Wick

variable {K V : Type} [Field K]

theorem pair (B : V → V → K) (x y : V) : pf B [x,y] = B x y := by
  simp [pf_cons,contract]

theorem four (B : V → V → K) (x y z w : V) :
    pf B [x,y,z,w] = B x y * B z w - B x z * B y w + B x w * B y z := by
  simp [pf_cons,contract]
  ring

theorem wickRatio : WickRatio := by
  intro K V _ side a b P law live
  have cross (x y) (hx : P x) (hy : P y) (diff : side x ≠ side y) :
      a x y = b x y := by
    rw [← pair a x y,← pair b x y]
    apply law
    · cases ex : side x <;> cases ey : side y <;> simp [Test,ex,ey] at diff ⊢
    · simp
    simp [hx,hy]
  have prod (x y z w) (hx : P x) (hy : P y) (hz : P z) (hw : P w)
      (ex : side x = true) (ey : side y = true) (ez : side z = false) (ew : side w = false) :
      a x y * a z w = b x y * b z w := by
    have eq := law [x,y,z,w] (by simp [Test,ex,ey,ez,ew]) (by simp) (by simp [hx,hy,hz,hw])
    rw [four,four,cross x z hx hz (by simp [ex,ez]),cross x w hx hw (by simp [ex,ew]),
      cross y z hy hz (by simp [ey,ez]),cross y w hy hw (by simp [ey,ew])] at eq
    linear_combination eq
  obtain ⟨u,v,hu,hv,eu,ev,na⟩ := live true
  obtain ⟨z,w,hz,hw,ez,ew,nc⟩ := live false
  have eq := prod u v z w hu hv hz hw eu ev ez ew
  have nb : b u v ≠ 0 := left_ne_zero_of_mul (eq ▸ mul_ne_zero na nc)
  let s := a u v / b u v
  have ns : s ≠ 0 := div_ne_zero na nb
  have ratio : a u v = s * b u v := (div_mul_cancel₀ _ nb).symm
  have second (x y) (hx : P x) (hy : P y) (ex : side x = false) (ey : side y = false) :
      a x y = s⁻¹ * b x y := by
    have rel := prod u v x y hu hv hx hy eu ev ex ey
    rw [ratio,mul_comm s,mul_assoc] at rel
    rw [← mul_left_cancel₀ nb rel,inv_mul_cancel_left₀ ns]
  refine ⟨s,ns,fun x y hx hy ↦ ?_⟩
  by_cases same : side x = side y
  · rw [ite_eq_left same]
    cases ex : side x with
    | false => exact second x y hx hy ex (same.symm.trans ex)
    | true =>
      have rel := prod x y z w hx hy hz hw ex (same.symm.trans ex) ez ew
      have t := second z w hz hw ez ew
      have t' : b z w = s * a z w := by rw [t,mul_inv_cancel_left₀ ns]
      rw [t',← mul_assoc,mul_comm (b x y)] at rel
      exact mul_right_cancel₀ nc rel
  rw [ite_eq_right same,one_mul,cross x y hx hy same]

end GroupOptimization.GeneralDeltaIP.Flow.Wick
