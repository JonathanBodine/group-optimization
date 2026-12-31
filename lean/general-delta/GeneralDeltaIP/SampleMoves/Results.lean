import GeneralDeltaIP.SampleMoves.Basic

/-! # A moving position stays far from other samples and both ends -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Sample

open Finset Function Filter
open scoped Classical

open Relations

variable {I J K X Y : Type} {a b k m n r s t h d l : ℕ}

theorem separation : Separation := by
  intro X G i j move d
  constructor
  · by_contra bad
    have h := Ultrafilter.eventually_not.mpr bad
    obtain ⟨t,e⟩ := boundedDiff G.pair (fun z ↦ i z.1) (fun z ↦ j z.2) d
      (h.mono fun _ a ↦ le_of_not_gt a)
    obtain ⟨x,y,z,xy,xz,yz⟩ := G.triple (move.and e)
    exact xy.1 (xz.2.trans yz.2.symm)
  by_contra bad
  have h := Ultrafilter.eventually_not.mpr bad
  obtain ⟨t,e⟩ := boundedDiff G.pair (fun z ↦ i z.2) (fun z ↦ j z.1) d
    (h.mono fun _ a ↦ le_of_not_gt a)
  obtain ⟨x,y,z,xy,xz,yz⟩ := G.triple (move.and e)
  exact yz.1 (xy.2.trans xz.2.symm)

theorem interior : Interior := by
  intro X G i n move fix bound d
  apply (project G _).1.mpr
  filter_upwards [(project G _).1.mp bound,fix,(separation G i (fun _ ↦ 0) move d).1,
    (separation G i n move d).1] with z h hz left right
  simp only [sub_zero,abs_of_nonneg h.1] at left
  rw [← hz,abs_of_nonpos (sub_nonpos.mpr h.2)] at right
  exact ⟨left,by omega⟩

end GroupOptimization.GeneralDeltaIP.Sample
