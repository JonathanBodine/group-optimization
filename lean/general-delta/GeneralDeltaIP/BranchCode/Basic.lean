import GeneralDeltaIP.BranchCode.Contract
import GeneralDeltaIP.Cutting.Count

/-! # Correspondence of the two descriptions on a branch -/

namespace GroupOptimization.GeneralDeltaIP.Gain.Panel

open Matrix

variable {D : Panel} {k L M : ℕ} {I : Box D.J.n} {x y : Fin D.J.n → ℤ}
  {v : Fin D.j → ℤ} {f : Fin D.J.h → ℤ} {t : Fin D.J.r → ℤ}

theorem mul_A (D : Panel) (x : Fin D.J.n → ℤ) :
    D.A *ᵥ x = Fin.append (D.H *ᵥ x) (D.P *ᵥ x) := by
  ext i
  cases i using Fin.addCases with
  | left i =>
    rw [Fin.append_left]
    change Fin.append (fun a ↦ D.H a) (fun a ↦ D.P a) (Fin.castAdd D.j i) ⬝ᵥ x = _
    rw [Fin.append_left]
    rfl
  | right i =>
    rw [Fin.append_right]
    change Fin.append (fun a ↦ D.H a) (fun a ↦ D.P a) (Fin.natAdd D.p i) ⬝ᵥ x = _
    rw [Fin.append_right]
    rfl

theorem Valid.equal_H (h : D.Valid k L)
    (hT : D.J.T *ᵥ x = D.J.T *ᵥ y) (hW : D.J.W *ᵥ x = D.J.W *ᵥ y) :
    D.H *ᵥ x = D.H *ᵥ y := by
  have ha := (h.same (x-y)).mpr ⟨by rw [mulVec_sub,hT,sub_self],by rw [mulVec_sub,hW,sub_self]⟩
  rw [mulVec_sub,sub_eq_zero,D.mul_A,D.mul_A] at ha
  ext i
  simpa using congrFun ha (Fin.castAdd D.j i)

theorem Valid.cover (h : D.Valid k L) (hx : D.feasible I x) :
    ∀ a, |(D.P *ᵥ x) a| ≤ ((D.J.n * L : ℕ) : ℤ) :=
  hx.1.gain_le h.entry

theorem Reads.exact (h : D.Reads M v f t) (hx : D.feasible I x) (hp : D.P *ᵥ x = v) :
    (D.J.retarget f t).fiber.Exact I x := by
  obtain ⟨hT,hW⟩ := h.2 x hx.2.1 hp hx.1.binary
  exact ⟨hx.1,hT,hx.2.2,hW⟩

theorem Valid.transmit (h : D.Valid k L) (hx : D.feasible I x)
    (he : (D.J.retarget f t).fiber.Exact I x) (hy : (D.J.retarget f t).fiber.Exact I y) :
    D.feasible I y :=
  ⟨hy.1,(h.equal_H (hy.2.1.trans he.2.1.symm) (hy.2.2.2.trans he.2.2.2.symm)).trans hx.2.1,
    hy.2.2.1⟩

end GroupOptimization.GeneralDeltaIP.Gain.Panel
