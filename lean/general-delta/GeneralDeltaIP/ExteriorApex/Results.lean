import GeneralDeltaChallenges.ExteriorApex
import GeneralDeltaIP.ExteriorVertex.Results
import GeneralDeltaIP.CyclicSparse.Results

/-! # Sparse obstructions after merging unused columns with the apex -/

namespace GroupOptimization.GeneralDeltaIP.Exterior

open Relations PairRepair Interpolation Matrix Module Function
open scoped Classical

theorem keepColumn : KeepColumn := by
  intro M _ a C x i ne
  have hit : i.val ∈ C := i.property.resolve_left ne
  have eq (j) : merge a C j = i ↔ j = i.val := by
    constructor
    · intro h
      by_cases hj : j ∈ C
      · simpa only [merge, dite_eq_left hj] using congrArg Subtype.val h
      have bad : a = i.val := by
        simpa only [merge, dite_eq_right hj] using congrArg Subtype.val h
      exact (ne bad.symm).elim
    rintro rfl
    apply Subtype.ext
    simp [merge, hit]
  have single : Replication.read (ZMod 2) (merge a C) (Pi.single i 1) =
      Pi.single i.val 1 := by
    funext j
    change (Pi.single i 1 : Bits ↥(insert a C)) (merge a C j) = (Pi.single i.val 1 : Bits M) j
    by_cases h : j = i.val
    · rw [eq j |>.mpr h, h, Pi.single_eq_same, Pi.single_eq_same]
    rw [Pi.single_eq_of_ne (mt (eq j).mp h), Pi.single_eq_of_ne h]
  have paired := pushDot (merge a C) x (Pi.single i 1)
  rwa [single, dotProduct_single, dotProduct_single, mul_one, mul_one] at paired

theorem restoreApex : RestoreApex := by
  intro M J _ _ a C f k fit
  have sub : C \ {a} ⊆ Set.range (Subtype.val : ↥(insert a C) → M) :=
    fun i hi ↦ ⟨⟨i, Set.mem_insert_of_mem a hi.1⟩, rfl⟩
  obtain ⟨V, rank, near⟩ := CyclicTest.pullCost f (C \ {a}) (push (merge a C) ∘ f)
    Subtype.val k Subtype.val_injective sub (fun j i hi ↦ keepColumn a C (f j) i hi.2) fit
  let e : Bits M := Pi.single a 1
  let L := Submodule.span (ZMod 2) {e}
  refine ⟨V ⊔ L, ?_, ?_⟩
  · have nz : e ≠ 0 := by
      intro eq
      have := congrFun eq a
      simp [e] at this
    have one : finrank (ZMod 2) L = 1 := finrank_span_singleton nz
    have := Submodule.finrank_sup_add_finrank_inf_eq V L
    omega
  intro j hj
  obtain ⟨y, hy, small⟩ := near j hj
  let c := f j a - y a
  refine ⟨y + c • e, Submodule.add_mem _ (Submodule.mem_sup_left hy)
    (Submodule.mem_sup_right (L.smul_mem c (Submodule.subset_span rfl))), ?_⟩
  refine le_trans (Set.ncard_le_ncard ?_) small
  rintro i ⟨nz, hi⟩
  have diff : i ≠ a := by
    rintro rfl
    apply nz
    simp [e, c]
  refine ⟨?_, hi, diff⟩
  simpa only [mem_support, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, e,
    Pi.single_eq_of_ne diff, smul_zero, add_zero] using nz

theorem levelSample : LevelSample := by
  intro M J _ _ a f D k fail
  obtain ⟨R, sub, rows, C, cols, bad⟩ := smallWitness f D (k+1) fail
  refine ⟨R, sub, rows, C, cols, ?_⟩
  intro fit
  obtain ⟨V, rank, near⟩ := restoreApex a C (fun j : R ↦ f j.val) k fit
  exact bad ⟨V, rank, fun j hj ↦ near ⟨j, hj⟩ (Set.mem_univ _)⟩

end GroupOptimization.GeneralDeltaIP.Exterior
