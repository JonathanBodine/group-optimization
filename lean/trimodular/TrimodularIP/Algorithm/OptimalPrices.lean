import TrimodularIP.Algorithm.Tangent

/-!
# Optimal multipliers in Lemma 3.5

Restrict the displacement domain to the kernel of the fixed rows. The
dual on this subspace has a nonnegative variable for every tight row.
Setting multipliers of fixed rows to zero keeps its value on the subspace.
-/

noncomputable section

namespace GroupOptimization.TrimodularIP.UnitBox

open Circuits Matrix Representatives Finset
open scoped Classical

variable {ι : Type} [Fintype ι] {n : ℕ} {X : UnitBox ι n} {v x : Fin n → ℝ}
  {ℓ w : Fin n → ℤ} {t p : ℤ} {B : Matrix (Fin n) (Fin n) ℤ}
  {D : Matrix (X.Tight v) (Fin n) ℤ} {b : X.Tight v → ℝ}

structure OptimalPrices (X : UnitBox ι n) (v : Fin n → ℝ) (ℓ : Fin n → ℤ)
    (b : X.Tight v → ℝ) : Prop where
  lower : 0 ≤ b
  fixed : ∀ i ∈ X.fixedAt v, b i = 0
  value : ∀ x, X.FixedOK x →
    b ⬝ᵥ X.changeAt v (x-v) = realVec ℓ ⬝ᵥ v - realVec ℓ ⬝ᵥ x

theorem optimalPrices_exist (hv : X.Feasible v)
    (ho : ∀ x, X.Feasible x → realVec ℓ ⬝ᵥ x ≤ realVec ℓ ⬝ᵥ v) :
    ∃ b, X.OptimalPrices v ℓ b := by
  let M := realMat (X.tightMatrix v)
  let W := LinearMap.ker (M.submatrix (fun i : X.fixedAt v ↦ i.val) id).mulVecLin
  let A := -(M.mulVecLin.comp W.subtype)
  let f := (row (realVec ℓ)).comp W.subtype
  have fixed (d : W) (i) (hi : i ∈ X.fixedAt v) : X.changeAt v d.val i = 0 :=
    congrFun (LinearMap.mem_ker.mp d.property) ⟨i,hi⟩
  have bound (d : W) (hd : A d ≤ 0) : f d ≤ 0 := by
    have ht : X.Tangent v d.val := ⟨neg_nonpos.mp hd,fixed d⟩
    exact ht.nonpositive hv ho
  obtain ⟨_,c,_,hc,he,_⟩ := finiteLPDuality A 0 f ⟨0,by rw [map_zero]⟩ ⟨0,bound⟩
  let b := fun i ↦ if i ∈ X.fixedAt v then (0:ℝ) else c i
  refine ⟨b,fun i ↦ ?_,fun i hi ↦ ite_eq_left hi,?_⟩
  · dsimp only [b]
    split
    · exact le_rfl
    · exact hc i
  intro x hx
  have hw : x-v ∈ W := by
    apply LinearMap.mem_ker.mpr
    ext i
    exact (changeAt_fixed (x := x) hv i.val i.property).trans (hx _ i.property)
  let d : W := ⟨x-v,hw⟩
  have heq : c ⬝ᵥ (-X.changeAt v (x-v)) = realVec ℓ ⬝ᵥ (x-v) := he d
  rw [dotProduct_neg,dotProduct_sub] at heq
  have hb : b ⬝ᵥ X.changeAt v (x-v) = c ⬝ᵥ X.changeAt v (x-v) := by
    apply sum_congr rfl
    intro i _
    unfold b
    split
    · rename_i hi
      rw [changeAt_fixed hv i hi,hx _ hi,mul_zero,mul_zero]
    · rfl
  rw [hb]
  linarith

theorem OptimalPrices.coordinates (hb : X.OptimalPrices v ℓ b)
    (h : X.Coordinates v B D w p) (hx : X.FixedOK x) :
    b ⬝ᵥ (realMat D *ᵥ coordinatesOf B v x) = realVec ℓ ⬝ᵥ v - realVec ℓ ⬝ᵥ x := by
  rw [h.inward]
  exact hb.value _ hx

end GroupOptimization.TrimodularIP.UnitBox
