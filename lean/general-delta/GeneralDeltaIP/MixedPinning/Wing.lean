import GeneralDeltaChallenges.Mixed
import GeneralDeltaIP.WingSpace.Joint
import GeneralDeltaIP.ThinTransport.Results

/-! # Pinning a private display in an arbitrary rational presentation -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Flow

open Finset Matrix Module Cap
open scoped Classical

open Gain

theorem joint_limit {N h r t c : ℕ} {T : Matrix (Fin t) (Fin N) ℤ}
    {M : Matrix (Fin h) (Fin N) ℤ} {P : Matrix (Fin r) (Fin N) ℤ}
    (eq : rowSpace T = rowSpace M ⊔ rowSpace P)
    (lim : PackLimit T univ c) : JointLimit M P c := by
  intro J inst x word load
  let e := (Fintype.equivFin J).symm
  apply lim _ (x ∘ e)
  · intro j
    obtain ⟨⟨box,ker⟩,bot,nz⟩ := word (e j)
    exact ⟨fun _ h ↦ (h (mem_univ _)).elim,box,int_combined_kernel_mono eq.le ker bot,nz⟩
  intro i
  exact (Equiv.sum_comp e (fun j ↦ x j i)).trans_le (load i)

theorem pin_display (pin : WingPin) (s c : ℕ) :
    ∃ k : ℕ, ∀ {N t : ℕ} (T : Matrix (Fin t) (Fin N) ℤ), Fits (WingFamily s) T →
      T *ᵥ (1 : Fin N → ℤ) = 0 → PackLimit T univ c →
        ∃ Z : Finset (Fin N), Z.card ≤ k ∧ Fits TUFamily (restrictCols (univ \ Z) T) := by
  obtain ⟨k,hk⟩ := pin s c
  refine ⟨k,?_⟩
  rintro N t T ⟨h,r,I,inst,M,P,D,pack,eq⟩ one lim
  have top : rowSpace M ≤ rowSpace T ⊔ rowSpace T := le_sup_left.trans (eq.ge.trans le_sup_left)
  have bot : rowSpace P ≤ rowSpace T ⊔ rowSpace T := le_sup_right.trans (eq.ge.trans le_sup_left)
  obtain ⟨Z,small,reg⟩ := hk M P D pack (int_combined_kernel_mono top one one)
    (int_combined_kernel_mono bot one one) (joint_limit eq lim)
  refine ⟨Z,small,?_⟩
  unfold Fits TUFamily restrictCols
  rw [read_joint eq]
  exact reg

end GroupOptimization.GeneralDeltaIP.Flow
