import GeneralDeltaChallenges.ActualGround
import GeneralDeltaIP.ActualThin.Results
import GeneralDeltaIP.ActualSelect.Results
import GeneralDeltaIP.CoreOriented.Results
import GeneralDeltaIP.ReadingProgram.Prepare
import GeneralDeltaIP.Cap.Duality

/-! # Preserving every relation in a grounded display -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Actual

open Finset Matrix Module Binary Function Cap Saturation
open Gain.Reading
open scoped Classical

variable {N m p k t d : ℕ} {A : Matrix (Fin N) (Fin m) ℤ} {L : Submodule ℚ (Fin N → ℚ)}

theorem selected_relations {s : Fin p → Fin m} {R : Set (Fin N → ℚ)}
    (hs : ∀ i, s i ∈ keep A R) (r) (hr : r ∈ R) :
    r ∈ dual (readings ℚ (A.submatrix id s)) := by
  apply mem_dual.mpr
  have sub : readings ℚ (A.submatrix id s) ≤ LinearMap.ker (dotProductBilin ℚ ℚ r) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    apply LinearMap.mem_ker.mpr
    exact (dotProduct_comm r _).trans ((mem_filter.mp (hs i)).2 r hr)
  intro y hy
  exact (dotProduct_comm _ _).trans (LinearMap.mem_ker.mp (sub hy))

theorem space_readings (A : Matrix (Fin N) (Fin m) ℤ) : space A = dual (readings ℚ A) := by
  rw [space,Cap.rowSpace,transpose_map,row_transpose]
  rfl

theorem packing {q : ℕ} (simple : ∀ e, Simple (A e)) (root : grounded A)
    (bound : rho (readings ℚ A) ≤ 2 ^ q) : Stable.Clause.Packing (physical A) q := by
  have ok : rho (space A) ≤ 2 ^ q := by rwa [space_readings,rho_dual]
  have ready := (prepared A simple root ok).2
  rw [Nat.log_pow (by decide : 1 < 2)] at ready
  intro u B dis bad
  exact ready.packing B dis bad

theorem build (retain : Preserve) (bound : SignedCap) : Repair := by
  intro N m t d k A L R simple near gap thinR
  have small := violations A L R near thinR
  obtain ⟨p,s,sel⟩ := select A simple (keep A R)
  have inj := sel.1
  have root := sel.2.2.1
  have ok := Core.simple_select simple inj
  obtain ⟨defect,loss⟩ := retain A _ s simple sel gap
  have cap := bound _ ok root (k := k + d*t) fun E ↦ by
    have := defect E
    omega
  refine ⟨p,s,inj,ok,root,selected_relations sel.2.1,?_,cap,packing ok root cap⟩
  exact (distance_triangle L (readings ℚ A) _).trans (Nat.add_le_add near (loss.trans (by omega)))

end GroupOptimization.GeneralDeltaIP.Actual
