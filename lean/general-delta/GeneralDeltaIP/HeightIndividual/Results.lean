import GeneralDeltaIP.HeightIndividual.Tests
import GeneralDeltaIP.Mirror.Basic

/-! # Restoring the unchanged blocks

Lift the individual tests simultaneously, then restore the original
coordinates outside the larger zone. Every comparison reads just one
block, so it sees either the full lift or the original reading.
-/

namespace GroupOptimization.GeneralDeltaIP.Terrain

open Finset Matrix Gain
open scoped Classical

variable {n : ℕ} {D : Atlas n} {B : Finset D.V}

private theorem nested {a b : ℕ} (le : a ≤ b) : D.zone B a ⊆ D.zone B b := by
  intro i hi
  obtain ⟨w,site,free,v,hv,path⟩ := (mem_filter.mp hi).2
  exact mem_filter.mpr ⟨mem_univ _,w,site,free,v,hv,path.mono (by exact fun _ h ↦ h) le⟩

private theorem readBlock (ok : D.Local) (j : D.J) {x y : Fin n → ℝ}
    (agree : ∀ i, D.owner i = D.block j → x i = y i) : D.reads j x = D.reads j y := by
  unfold Atlas.reads dotProduct
  refine sum_congr rfl fun i _ ↦ ?_
  by_cases zero : D.z j i = 0
  · simp [realGain,zero]
  rw [agree i (ok.support j i zero)]

theorem localChangeOf (make : Reset) : LocalChange := by
  intro n k H D U B F δ ok clean pres bound stable pos
  refine ⟨sdiff_subset,?_⟩
  intro x interior ker
  obtain ⟨p,real⟩ := (pres x interior.1).mp ker
  have old (i) : 0 ≤ x i ∧ x i ≤ 1 := by
    by_cases hi : i ∈ F
    · exact ⟨pos.le.trans (interior.2 i hi).1,(interior.2 i hi).2⟩
    simp [interior.1 i hi]
  let q := D.reset B H δ p
  have trim : D.Trimmed B H δ p q := make D B δ p ok.toLocal stable pos real.1
    (bound x p interior.1 (fun i ↦ by rw [abs_of_nonneg (old i).1]; exact (old i).2) real)
  let S := F \ D.zone B (2*H)
  let A := D.zone B (reach H δ)
  let u := fun i ↦ if i ∈ S then room H else 0
  have space : 1 ≤ room H := by unfold room; simp
  have ord (i) : (0 : Fin n → ℝ) i ≤ u i := by
    unfold u
    split
    · exact zero_le_one.trans space
    exact le_rfl
  obtain ⟨y,box,test⟩ := ok.lift 0 u q ord trim.odd
    (individual D B F δ x p q ok.toLocal clean pos interior real trim)
  let z := fun i ↦ if i ∈ A then y i else x i
  have supp : On S z := by
    intro i hi
    by_cases mem : i ∈ A
    · have zero : u i = 0 := ite_eq_right hi
      exact (ite_eq_left mem).trans (le_antisymm ((box i).2.trans_eq zero) (box i).1)
    have outside : i ∉ F := fun hf ↦ hi (mem_sdiff.mpr ⟨hf,fun h ↦
      mem (nested (by unfold reach; omega : 2*H ≤ reach H δ) h)⟩)
    exact (ite_eq_right mem).trans (interior.1 i outside)
  refine ⟨z,supp,fun i ↦ ?_,?_,fun i hi ↦ ite_eq_right hi⟩
  · unfold z
    split
    · refine ⟨(box i).1,(box i).2.trans ?_⟩
      unfold u
      split
      · exact le_rfl
      exact zero_le_one.trans space
    exact ⟨(old i).1,(old i).2.trans space⟩
  have onF : On F z := fun i hi ↦ supp i fun h ↦ hi (mem_sdiff.mp h).1
  refine (pres z onF).mpr ⟨q,trim.odd,fun j ↦ ?_⟩
  by_cases hit : D.touches B (reach H δ) (D.block j)
  · refine (readBlock ok.toLocal j (x := z) (y := y) ?_).trans (test.2 j)
    intro i owner
    exact ite_eq_left (mem_filter.mpr ⟨mem_univ _,owner.symm ▸ hit⟩)
  rw [trim.agrees j hit,← real.2 j]
  refine readBlock ok.toLocal j fun i owner ↦ ite_eq_right ?_
  intro mem
  exact hit (owner ▸ (mem_filter.mp mem).2)

end GroupOptimization.GeneralDeltaIP.Terrain
