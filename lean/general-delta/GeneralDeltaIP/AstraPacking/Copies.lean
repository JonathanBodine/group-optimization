import GeneralDeltaIP.AstraPacking.Maximum
import GeneralDeltaIP.AstraPacking.Projection
import GeneralDeltaIP.Paper7.CopyLocal
import GeneralDeltaIP.Paper7.Longest

/-! # Lemma 17.9. Reduction to signed copies without minor assumptions -/
noncomputable section
namespace GroupOptimization.GeneralDeltaIP.AstraPacking
open Matrix Finset Gain Paper.S7
open scoped Classical

variable {N h r m : ℕ} {G : Type} [AddCommGroup G]
  {T : Matrix (Fin h) (Fin N) ℤ} {W : Matrix (Fin r) (Fin N) ℤ}
  {γ : Fin N → G}

open Expansion Gain.LocalStep
open private on_independent from GeneralDeltaIP.Paper7.CopyLocal

theorem signedCopies {ε : ℝ} {L : ℕ} (test : CopyTest T W ε L) :
    LongestTest (lattice T) W ε L := by
  intro x hx m f hf A s u p ind sign nz cost gain
  let t := fun i ↦ if i ∈ A then s i else 0
  let V := copied W (parent f) (Expansion.sign x f)
  have sect : SectionTest (copied T (parent f) (Expansion.sign x f)) V ε L :=
    test _ (surj f) _ (fun _ ↦ Gain.SignedCopies.unit _)
  have e : readings V (part f) = readings W f := by
    funext i
    unfold readings V
    rw [kernel,recover hf.toParts]
  have bound (i) : -1 ≤ t i ∧ t i ≤ 1 := by
    unfold t
    split
    next h => rcases (abs_eq (by decide : (0:ℤ) ≤ 1)).mp (sign i h) with e|e <;> omega
    omega
  have sub : A ⊆ active t := by
    intro i hi
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    rw [show t i = s i by simp [t,hi]]
    exact abs_ne_zero.mp ((sign i hi).trans_ne one_ne_zero)
  have level : ∑ i ∈ A, (u i * (t i : ℚ)) • ratGain (readings V (part f) i) =
      (L : ℚ) • ratGain p := by
    rw [e,← gain]
    exact sum_congr rfl fun i hi ↦ by simp [t,hi,readings]
  obtain ⟨y,k,g,b⟩ := on_independent sect (word f) (maximal hf) bound sub
    (by rw [e];exact ind) nz cost level
  rw [kernel] at k
  unfold V at g
  rw [kernel] at g
  exact ⟨_,k,g,signed_box hf.toParts A b⟩

theorem copies : Copies := by
  intro r L ε hr hL hε le
  obtain ⟨B,pos,k⟩ := longestSplitting r L ε hr hL hε le
  exact ⟨B,pos,fun T W test ↦ ⟨signedCopies test,k _ _ (signedCopies test)⟩⟩

end GroupOptimization.GeneralDeltaIP.AstraPacking