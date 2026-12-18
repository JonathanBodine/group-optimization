import OAI.Optimization.LinearProgramming.Compression.RequestNativeRAM

/-! Bounded rational rounding from a strict affine comparison oracle for an
arbitrary real vector. -/
namespace OAI
namespace Optimization
namespace LinearProgramming
namespace Compression
namespace RequestTable

open _root_.OAI.Optimization.LinearProgramming.Lattice

/-- The same sign-only rational rounding applies to a real vector through
any strict affine-negative comparison procedure. -/
abbrev roundedFor {d : ℕ} (neg : (Fin d → ℤ) → ℤ → Bool) : Fin d → ℚ :=
  let M := (d+2)*(requestCutoff d+3)
  computeCommitWith M (lllShortSelector M) neg

theorem roundedFor_spec {d : ℕ} (v : Fin d → ℝ) (neg : (Fin d → ℤ) → ℤ → Bool)
    (hneg : ∀ a c, neg a c=true ↔ requestForm v a+c<0) :
    let M := (d+2)*(requestCutoff d+3)
    let w := roundedFor neg
    (∀ i, (w i).num.natAbs.size ≤ RequestScreen.requestRoundBitsFormula d ∧
      (w i).den.size ≤ RequestScreen.requestRoundBitsFormula d) ∧
    RequestSigns v (fun i => w i) M := by
  intro M w
  have hM : 0<M := by dsimp [M]; positivity
  obtain ⟨height,_,hs⟩ := computeCommitWith_spec v hM (lllShortSelector M)
    (lllShortSelector_correct (Nat.succ_pos d) hM) neg hneg
  refine ⟨?_,hs⟩
  intro i
  have cap := RequestScreen.requestRoundBits_width d
  exact ⟨(height i).1.trans cap,(height i).2.trans cap⟩

variable {ι : Type*}

end RequestTable
end Compression
end LinearProgramming
end Optimization
end OAI
