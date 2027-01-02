import GroupOptimization.DeltaModularIP.CutTheoremForSignedGraphs.CharacterSumsOfPfaffians

noncomputable section

namespace GroupOptimization.DeltaModularIP.Cut

open Matrix Module
open scoped Classical

variable {V E R G I J K : Type}

/-! ## Statements -/

open PortGraph
open DirectedPaths
open Shared.Flow
open private extendDerivation from GroupOptimization.EP.CharacterCut

/-- Lemma I.13 (A failed test). A missing label gives a nontrivial character
indistinguishable from 1 by pairs and quadruples on subspaces of codimension below c. -/
theorem failedTest [Fintype V] [Fintype E] [Fintype R] [AddCommGroup G] [Fintype G]
    (H : PortGraph V E R G) (ρ : G) (hρ : H.Missing ρ) :
    ∃ (ψ : AddChar G ℂ) (YA : Submodule H.𝔽 (H.A → H.𝔽)) (YB : Submodule H.𝔽 (H.B → H.𝔽)),
      ψ ≠ 1 ∧ finrank H.𝔽 ((H.A → H.𝔽) ⧸ YA) < c G ∧
      finrank H.𝔽 ((H.B → H.𝔽) ⧸ YB) < c G ∧ H.FailedTests ψ YA YB := by
  classical
  let : LinearOrder (Node E R) := LinearOrder.lift' (Fintype.equivFin _) (Fintype.equivFin _).injective
  let U := (H.A → H.𝔽) ⊕ (H.B → H.𝔽)
  let side : U → Bool := Sum.elim (fun _ ↦ true) (fun _ ↦ false)
  let vec : U → R → H.𝔽 := Sum.elim (H.extend H.A) (H.extend H.B)
  let B := fun (χ : AddChar G ℂ) (x y : U) ↦ H.form χ (vec x) (vec y)
  let w := fun χ : AddChar G ℂ ↦ algebraMap ℂ H.𝔽 (χ (-ρ)) * Pf (H.T χ)
  have nz : w 1 ≠ 0 := by
    simpa [w] using ((matchings H ∅).2.2.2.1 1).1
  have card := (characters G).1
  have eq (L : List U) (test : Wick.Test side L)
      (short : L.length ≤ 4 * (Fintype.card (AddChar G ℂ) - 1)) :
      ∑ χ, w χ * Wick.pf (B χ) L = 0 := by
    rw [card] at short
    let j := (L.filter side).length
    have len : L.length = 2*j := by
      unfold Wick.Test at test
      rw [List.length_eq_length_filter_add side,← test,two_mul]
    obtain ⟨u,hu⟩ : ∃ u : Fin (2*j) → U, (List.finRange (2*j)).map u = L := by
      rw [← len]
      exact ⟨L.get,List.map_get_finRange L⟩
    let C : Matrix R (Fin (2*j)) H.𝔽 := Matrix.of fun f i ↦ vec (u i) f
    have cols : H.BalancedColumns C := by
      refine ⟨(List.finRange (2*j)).toFinset.filter (fun i ↦ side (u i)),?_,?_⟩
      · rw [(List.nodup_finRange _).card_eq_countP]
        have hc := congrArg (List.countP side) hu
        rw [List.countP_map,List.countP_eq_length_filter (p := side)] at hc
        simpa [Function.comp_def] using hc
      · intro i f h
        simp only [List.toFinset_finRange,Finset.mem_filter,Finset.mem_univ,true_and]
        change vec (u i) f ≠ 0 at h
        revert h
        cases u i <;> by_cases hf : f ∈ H.A <;>
          simp [side,vec,Sum.elim,extend,PortGraph.B,hf]
    refine Eq.trans ?_ (characterSumsOfPfaffians H ρ hρ j (by omega) C cols)
    apply Finset.sum_congr rfl
    intro χ _
    apply congrArg (w χ * ·)
    rw [← hu,Wick.pf_map,pfaffians_aux_wick,Fin.sort_univ,Matrix.mul_assoc]
    rfl
  obtain ⟨ψ,L,hψ,short,law⟩ := Wick.wickTest side B w 1 nz eq
  rw [card] at short
  let D (S : Set R) : (S → H.𝔽) →ₗ[H.𝔽] ((AddChar G ℂ × Fin L.length) → H.𝔽) :=
    { toFun := fun x i ↦ H.form i.1 (vec (L.get i.2)) (H.extend S x)
      map_add' := by
        intro x y
        have add : H.extend S (x + y) = H.extend S x + H.extend S y := by
          ext f
          by_cases h : f ∈ S <;> simp [extend,h]
        ext i
        simp only [form,add,mulVec_add,dotProduct_add,Pi.add_apply]
      map_smul' := by
        intro c x
        have scale : H.extend S (c • x) = c • H.extend S x := by
          ext f
          by_cases h : f ∈ S <;> simp [extend,h]
        ext i
        simp [form,scale,mulVec_smul,dotProduct_smul] }
  have codim (S : Set R) :
      finrank H.𝔽 ((S → H.𝔽) ⧸ LinearMap.ker (D S)) < c G := by
    rw [(D S).quotKerEquivRange.finrank_eq]
    apply lt_of_le_of_lt (LinearMap.range (D S)).finrank_le
    rw [finrank_pi,Fintype.card_prod,Fintype.card_fin,card]
    have pos := Fintype.card_pos (α := G)
    calc
      _ < Fintype.card G * (4 * Fintype.card G) :=
        Nat.mul_lt_mul_of_pos_left (by omega) pos
      _ = _ := by unfold c; ring
  have freeA (x) (hx : x ∈ LinearMap.ker (D H.A)) : Wick.Free B L (.inl x) := by
    intro χ y hy
    obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hy
    exact congrFun (LinearMap.mem_ker.mp hx) (χ,i)
  have freeB (x) (hx : x ∈ LinearMap.ker (D H.B)) : Wick.Free B L (.inr x) := by
    intro χ y hy
    obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hy
    exact congrFun (LinearMap.mem_ker.mp hx) (χ,i)
  refine ⟨ψ,_,_,hψ,codim H.A,codim H.B,?_,?_⟩
  · intro x hx y hy
    have e := law [.inl x,.inr y] rfl (by simp) (by simp [freeA x hx, freeB y hy])
    rw [Wick.pair,Wick.pair] at e
    exact e
  · intro x hx x' hx' y hy y' hy'
    exact law [.inl x,.inl x',.inr y,.inr y'] rfl (by simp)
      (by simp [freeA x hx,freeA x' hx',freeB y hy,freeB y' hy'])

end GroupOptimization.DeltaModularIP.Cut
end
