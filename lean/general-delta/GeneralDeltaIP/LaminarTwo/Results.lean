import GeneralDeltaIP.LaminarRun.Results
import GeneralDeltaIP.LaminarPartition.Results
import GeneralDeltaIP.LaminarSample.Results
import GeneralDeltaIP.LaminarMerge.Results
import GeneralDeltaIP.LaminarRestore.Results

/-! # Merging any two compatible parts at a uniform cost -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Laminar

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Block PairRepair

variable {I J L K : Type} {A B C D X Y Z : Set I} {P Q : Set (Set I)}
    {R S T : Set J} {f g h : J → Bits I} {i j l : J} {x y z : I} {m n k r t : ℕ}

theorem firstPartition : FirstPartition := firstPartition_of_run run

theorem colorBound_mono : Monotone colorBound := by
  intro x y h
  unfold colorBound
  gcongr

theorem twoParts : TwoParts := by
  intro k pos
  obtain ⟨t,thin⟩ := thinSamples 4 128 k pos
  refine ⟨4*t + 128*t + colorBound (2 * (2^4)^t),?_⟩
  intro I J _ _ f no A B apart ca cb
  let P : Set (Set I) := {A,B}
  have spl : parts P := by
    rintro X (rfl | xa) Y (rfl | yb) ne
    · exact (ne rfl).elim
    · change Y = B at yb
      exact yb.symm ▸ apart
    · change X = B at xa
      exact xa.symm ▸ apart.symm
    · exact (ne (Eq.trans (show X = B from xa) (show Y = B from yb).symm)).elim
  have start : restricted f Set.univ P := by
    constructor
    · rintro X (rfl|h)
      · exact ca
      change X = B at h
      exact h.symm ▸ cb
    intro i hi X hx Y hy Z hz _ _ _
    simp only [P,Set.mem_insert_iff,Set.mem_singleton_iff] at hx hy hz
    grind
  have cover : ⋃₀ P = A ∪ B := by simp [P]
  have step : ∀ R Q, parts Q → restricted f R Q → ¬localFit f R Q →
      ∃ p : Sample f 4 128, taken p R Q ∧ restricted f (remove p R) (divide p Q) := by
    intro R Q h ok bad
    obtain ⟨p,mem⟩ := activeSample f R Q h ok.2 bad
    exact ⟨p,mem,preserve p R Q mem ok⟩
  rcases run f 4 128 (restricted f) (localFit f) step t _ P spl start with
    ⟨s,_,next⟩|⟨S,Q,stage,ok,fit⟩
  · exact (no (thin f s next)).elim
  have sub : ⋃₀ Q ⊆ A ∪ B := by
    rw [← cover]
    intro x hx
    obtain ⟨X,hX,h⟩ := Set.mem_sUnion.mp hx
    obtain ⟨Y,hY,inc⟩ := (stage.fine.2 X hX).1
    exact Set.mem_sUnion_of_mem (inc h) hY
  obtain ⟨g,lam,mem,cost⟩ := mergeParts f S Q stage.apart ok.1 ok.2 fit
  obtain ⟨h,off,good,rank⟩ := restore f g S _ _ _ sub lam mem cost
  refine ⟨h,off,good,le_trans rank ?_⟩
  have pp : P.ncard ≤ 2 := (Set.ncard_insert_le ..).trans (by simp)
  have small := stage.size.trans (Nat.mul_le_mul_right _ pp)
  have cs := stage.cols
  rw [cover] at cs
  have rs : Sᶜ.ncard ≤ 4*t := by rw [Set.compl_eq_univ_sdiff]; exact stage.rows
  exact Nat.add_le_add (Nat.add_le_add rs cs) (colorBound_mono small)

end GroupOptimization.GeneralDeltaIP.Laminar
