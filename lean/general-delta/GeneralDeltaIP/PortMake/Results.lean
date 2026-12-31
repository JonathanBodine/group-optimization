import GeneralDeltaChallenges.PortLocate
import GeneralDeltaIP.RegularFromCap.Saturated

/-! # Computing common chart rules from redundant row generators -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.PortSign

open Finset Matrix Module GroupSFM GroupSFM.Machine GroupConstrainedIP
open OddPivot RecoverRegular
open scoped Classical

open private independent sameRows from GeneralDeltaIP.RegularFromCap.Saturated

private theorem matchDim {ι : Type} {K L : Submodule ℚ (ι → ℚ)} {X : Set ι}
    (h : Matches X K L) : finrank ℚ K = finrank ℚ L := by
  have inv (x : ι → ℚ) : flip X (flip X x) = x := by
    funext i
    by_cases hi : i ∈ X <;> simp [flip,hi]
  let e : K ≃ₗ[ℚ] L :=
    { toFun := fun x ↦ ⟨flip X x,(h _).mp x.property⟩
      invFun := fun y ↦ ⟨flip X y,(h _).mpr (by rw [inv]; exact y.property)⟩
      left_inv := fun x ↦ Subtype.ext (inv x)
      right_inv := fun y ↦ Subtype.ext (inv y)
      map_add' := by
        intro x y
        ext i
        by_cases hi : i ∈ X <;> simp [flip,hi,add_comm]
      map_smul' := by
        intro c x
        ext i
        by_cases hi : i ∈ X <;> simp [flip,hi] }
  exact e.finrank_eq

private theorem selectRows {Ω : Type} {E : Env Ω} {r n : Ω → ℕ}
    {A : ∀ i, Matrix (Fin (r i)) (Fin (n i)) ℤ}
    (data : SP E (fun i ↦ .integerMatrix (A i))) :
    ∃ (p : Ω → ℕ) (H : ∀ i, Matrix (Fin (p i)) (Fin (n i)) ℤ),
      SP E (fun i ↦ .integerMatrix (H i)) ∧ ∀ i, Cap.Presents (H i) (Cap.rowSpace (A i)) := by
  have mat : SP E (fun i ↦ .mat (overQ (A i))) := data
  have ids := mat.greedyOrder mat.len.empty (fun _ ↦ rfl)
  exact ⟨_,fun i ↦ independent (A i),mat.pickRows ids,fun i ↦ sameRows (A i)⟩

theorem makeRulesOf (c : Charts) (rc : RuleCode) : MakeRules := by
  intro Ω E r s n A B dim a b compatible
  obtain ⟨p,H,left,h⟩ := selectRows (A := A) a
  obtain ⟨q,G,right,g⟩ := selectRows (A := B) b
  have eq : p = q := by
    funext i
    obtain ⟨_,matchX⟩ := compatible i
    exact (h i).dim.symm.trans ((matchDim matchX).trans (g i).dim)
  subst q
  let I := fun i ↦ Normal.cols (h i).1
  have v (i) : valid (H i) (I i) := (Normal.unit (h i).1).ne_zero
  have common (i) := c (H i) (G i) (I i) (v i) (g i).1 (by
    rw [(h i).2,(g i).2]
    exact compatible i)
  have mat : SP E (fun i ↦ .mat (overQ (H i))) := left
  have tr := mat.transposed dim
  have order : SP E (fun i ↦ indices (I i)) :=
    tr.greedyOrder tr.len.empty (fun i ↦ Normal.rank (h i).1)
  have first := chartCode (H := H) order dim left v
  have second := chartCode (H := G) order dim right (fun i ↦ (common i).1)
  refine ⟨_,rc dim order first second,fun i X ↦ ?_⟩
  rw [← (h i).2,← (g i).2]
  exact (common i).2 X

end GroupOptimization.GeneralDeltaIP.PortSign
