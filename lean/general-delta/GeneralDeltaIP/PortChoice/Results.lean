import GeneralDeltaChallenges.PortChart
import GeneralDeltaIP.PortMatch.Results
import GeneralDeltaIP.PortConnected.Results

/-! # Choosing a common signing for the private and extended row spaces -/

namespace GroupOptimization.GeneralDeltaIP.PortChart

open Matrix Binary PortSign Saturation

theorem reduce_mat {E : Type} {r : ℕ} (A : Table E r ℤ) :
    A.reduce.mat = A.mat.map (Int.castRingHom Bin) := by
  ext i j
  cases i using Fin.cases with
  | zero => rfl
  | succ i => cases i using Fin.cases <;> rfl

theorem signChoice : SignChoice := by
  intro E _ r A Q P signed clean spans
  obtain ⟨sub,capQ,capP,link⟩ := clean
  obtain ⟨privateRows,allRows⟩ := spans
  rw [reduce_mat] at allRows
  have tu : (layout A.T A.a A.b).IsTotallyUnimodular := signed
  have base : A.T.IsTotallyUnimodular := tu.submatrix (fun i : Fin r ↦ i.succ.succ) Sum.inl
  obtain ⟨bound,eq⟩ := tu_lift base
  have cap : Cap.rho (Cap.rowSpace A.T) = 1 :=
    le_antisymm (Cap.rho_le_iff.mpr bound) (Cap.rho_pos _)
  obtain ⟨_,matchQ⟩ := singleMatch _ Q cap capQ (eq.trans privateRows)
  have connected := (linkSigns (dualMatch matchQ)).mpr link
  exact layoutMatch A.T A.a A.b Q P tu connected capQ capP sub privateRows allRows

end GroupOptimization.GeneralDeltaIP.PortChart
