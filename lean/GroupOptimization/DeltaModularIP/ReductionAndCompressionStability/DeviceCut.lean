import GroupOptimization.DeltaModularIP.ReductionAndCompressionStability.Definitions

noncomputable section

namespace GroupOptimization.DeltaModularIP.Reduction

open Module Function
open GroupOptimization.DeltaModularIP renaming pin → cleared
open scoped Classical

variable {E C F T : Type}

/-! ## Statements -/

open Shared

/-- Equation (B.9), device cut. For a compression in Theorem 6.11(1),
the codimension of the sum of the two sections at a device equals its
cut order and is at most two. -/
theorem deviceCut [Fintype E] [Fintype F] (V : BinarySpace E) (Vbar : BinarySpace F)
    (D : Compression E F) (compression : D.Realizes V Vbar) (i : Fin D.count) :
    let A := deviceSet D i
    conn V A = finrank (ZMod 2) V - finrank (ZMod 2) (sect V A) -
      finrank (ZMod 2) (sect V Aᶜ) ∧ conn V A ≤ 2 := by
  intro A
  have sec := Binary.finrank_sectionSpace_add_finrank_project V Aᶜ
  rw [compl_compl] at sec
  constructor
  · rw [conn, proj_eq, sect_eq, sect_eq]
    omega
  let U := (D.device i).rel
  let f := LinearMap.fst (ZMod 2) Input (A → ZMod 2)
  let g := LinearMap.snd (ZMod 2) Input (A → ZMod 2)
  let S := sect V A
  have sub : proj V A ≤ U.map g := by
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨y, _, _, localize⟩ := (compression.2 x).mp hx
    obtain ⟨z, hz, _⟩ := localize i
    exact ⟨_, hz, rfl⟩
  have zero : U ⊓ LinearMap.ker f ≤ U ⊓ LinearMap.ker (S.mkQ.comp g) := by
    rintro ⟨z, x⟩ ⟨hx, hz⟩
    have h : z = 0 := LinearMap.mem_ker.mp hz
    subst z
    refine ⟨hx, LinearMap.mem_ker.mpr (Submodule.Quotient.mk_eq_zero S |>.mpr ?_)⟩
    let w : E → ZMod 2 := fun e ↦ if h : e ∈ A then x ⟨e, h⟩ else 0
    have off (e) (h : e ∉ A) : w e = 0 := dite_eq_right h
    refine Binary.mem_sectionSpace.mpr ⟨w, (compression.2 _).mpr ?_,
      funext fun e ↦ off e e.property, funext fun e ↦ dite_eq_left e.property⟩
    refine ⟨0, Vbar.zero_mem, fun e ↦ (off e ?_).symm, fun j ↦ ⟨0, ?_, ?_⟩⟩
    · intro h
      cases e.property.symm.trans (show D.tag e.val = some i from h)
    · by_cases same : j = i
      · subst j
        have eq : (fun e : {e // D.tag e = some i} ↦ w e.val) = x :=
          funext fun e ↦ dite_eq_left e.property
        rw [eq]
        exact hx
      have eq : (fun e : {e // D.tag e = some j} ↦ w e.val) = 0 :=
        funext fun e ↦ off e fun h ↦ same (Option.some.inj (e.property.symm.trans h))
      rw [eq]
      exact (D.device j).rel.zero_mem
    exact fun j ↦ (map_zero j.val).symm
  have rank := Binary.finrank_map_add_finrank_inf_ker (proj V A) S.mkQ
  rw [Submodule.ker_mkQ, inf_eq_right.mpr (show S ≤ proj V A from
    Binary.sectionSpace_le_project V A)] at rank
  have le := Submodule.finrank_mono (Submodule.map_mono (f := S.mkQ) sub)
  have eqmap : (U.map g).map S.mkQ = U.map (S.mkQ.comp g) := (Submodule.map_comp _ _ _).symm
  rw [eqmap] at le
  have cmp := Submodule.finrank_mono zero
  have r1 := Binary.finrank_map_add_finrank_inf_ker U f
  have r2 := Binary.finrank_map_add_finrank_inf_ker U (S.mkQ.comp g)
  have small : finrank (ZMod 2) (U.map f) ≤ 2 := by
    simpa [Input] using (U.map f).finrank_le
  change finrank (ZMod 2) (proj V A) - finrank (ZMod 2) S ≤ 2
  rw [← rank, Nat.add_sub_cancel]
  refine le.trans (le_trans ?_ small)
  exact Nat.le_of_add_le_add_right ((Nat.add_le_add_left cmp _).trans (r2.trans r1.symm).le)

end GroupOptimization.DeltaModularIP.Reduction
end
