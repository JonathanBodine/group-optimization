import GeneralDeltaIP.RepairTransport.Results
import GeneralDeltaIP.RepairStart.Results
import GeneralDeltaIP.RepairSwap.Results
import GeneralDeltaIP.RepairUnits.Results

/-! # A single linear lift for all short representatives -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.PairRepair

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Block

variable {I J E M : Type} {U V W L Q : Space I} {A B C D F G K O P S T : Set I}
    {x y z : Bits I} {m n r s t : ℕ}

theorem shortLift_of_swap (sw : SwapFrame) (fr : FrameAtom) (start : StartLift) :
    ShortLift := by
  intro I _ U O K m s large
  obtain ⟨V,l,B,hB⟩ := start U O K m s
  refine ⟨V,l,?_⟩
  intro x atom
  let L := {A : Set I | ShortFrame V O K m A}
  obtain ⟨A,bas,minimal⟩ := Set.exists_min_image L (fun A ↦ size A x) L.toFinite
    (show L.Nonempty from ⟨B,hB⟩)
  change ShortFrame V O K m A at bas
  obtain ⟨i,hi,hit⟩ : ∃ i ∈ A, x i ≠ 0 := by
    by_contra! miss
    exact atom.2.1 (by rw [bas.2.1.1 x atom.1 miss]; exact fun _ _ ↦ rfl)
  obtain ⟨y,hy,unit⟩ := (onUnits V A).mp bas.2.1.2 i hi
  have live : y i = 1 := by simp [unit i hi]
  have nz : ¬ zeroOn K y := fun h ↦ one_ne_zero (live.symm.trans (h i (bas.1 hi)))
  have sub : support y ∩ K ⊆ support x ∩ K := by
    rintro j ⟨hj,hk⟩
    refine ⟨?_,hk⟩
    intro eq
    have ne : j ≠ i := fun e ↦ hit (e ▸ eq)
    have out : j ∉ A := fun ha ↦ hj ((unit j ha).trans (ite_eq_right ne))
    have ok := shortFrame_swap sw fr s large l bas hi (show release V A i y from ⟨hy,unit⟩)
      hk out hj
    apply (minimal _ ok).not_gt
    refine Set.ncard_lt_ncard ⟨?_,fun rev ↦ ?_⟩
    · rintro a ⟨ha,h⟩
      rcases h with rfl | h
      · exact (ha eq).elim
      exact ⟨ha,h.1⟩
    have b := (rev (show i ∈ support x ∩ A from ⟨hit,hi⟩)).2
    exact b.elim (Ne.symm ne) (fun z ↦ z.2 rfl)
  have eq := l.2.1.agree hy atom.1 (atom.2.2 y hy nz sub)
  rw [← eq]
  exact bas.2.2 i hi y ⟨hy,unit⟩

theorem shortLift : ShortLift := shortLift_of_swap swapFrame frameAtom startLift

end GroupOptimization.GeneralDeltaIP.PairRepair
