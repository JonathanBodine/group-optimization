import GeneralDeltaChallenges.Paper6Charts

/-! # Reading the coefficients of the local row graph -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Paper.S6.Charts

open Finset Matrix Binary Polyhedra PortSign PortMinor PortMap
open scoped Classical

variable {n p k r : ℕ} {T : Mat ℤ p n} {A : Mat ℤ r n} {e : Fin p ⊕ Fin k ≃ Fin n}

variable {R : Type} [CommRing R]

theorem read_marks (w : Fin r → R) (j : Fin r) :
    (w ᵥ* (marks r).map (Int.castRingHom R)) j.castSucc = w j := by
  have ne : j.castSucc ≠ Fin.last r := by intro h; have := congrArg Fin.val h; simp at this; omega
  simp [vecMul,dotProduct,marks,ne]

theorem close_marks (w : Fin r → R) :
    (w ᵥ* (marks r).map (Int.castRingHom R)) (Fin.last r) = -∑ j, w j := by
  have ne (i : Fin r) : Fin.last r ≠ i.castSucc := by intro h; have := congrArg Fin.val h; simp at this; omega
  simp [vecMul,dotProduct,marks,ne]

theorem private_row (piv : T.submatrix id (e ∘ Sum.inl) = 1) (u : Fin p → R) (j : Fin p) :
    (u ᵥ* T.map (Int.castRingHom R)) (e (.inl j)) = u j := by
  have val (i) : T i (e (.inl j)) = if i = j then 1 else 0 := by
    simpa [Matrix.one_apply] using congrArg (fun M ↦ M i j) piv
  simp [vecMul,dotProduct,val,apply_ite]

theorem row_product (z : Fin p ⊕ Fin r → R) :
    z ᵥ* (rows T A).map (Int.castRingHom R) =
      Sum.elim (z ∘ Sum.inl ᵥ* T.map (Int.castRingHom R) +
        z ∘ Sum.inr ᵥ* A.map (Int.castRingHom R))
        (z ∘ Sum.inr ᵥ* (marks r).map (Int.castRingHom R)) := by
  have eq : (rows T A).map (Int.castRingHom R) = fromBlocks
      (T.map (Int.castRingHom R)) 0 (A.map (Int.castRingHom R)) ((marks r).map (Int.castRingHom R)) := by
    ext (i|i) (j|j) <;> simp [rows]
  rw [eq,vecMul_fromBlocks,vecMul_zero,zero_add]

theorem row_iff (g : Ready T A e) (x : Fin n → R) (q : Fin (r+1) → R) :
    RowGraph T A x q ↔ ∃! z, z ᵥ* (rows T A).map (Int.castRingHom R) = Sum.elim x q := by
  constructor
  · rintro ⟨u,w,rfl,rfl⟩
    refine ⟨Sum.elim u w,row_product _,fun y eq ↦ ?_⟩
    dsimp only at eq
    rw [row_product] at eq
    have z : y ∘ Sum.inr = w := by
      funext j
      have atJ := congrFun eq (.inr j.castSucc)
      simp only [Sum.elim_inr,read_marks] at atJ
      exact atJ
    have e' : y ∘ Sum.inl ᵥ* T.map (Int.castRingHom R) = u ᵥ* T.map (Int.castRingHom R) := by
      apply add_right_cancel (b := w ᵥ* A.map (Int.castRingHom R))
      funext j
      simpa only [Sum.elim_inl,z] using congrFun eq (.inl j)
    funext j
    cases j with
    | inl j =>
      have h := congrFun e' (e (.inl j))
      rw [private_row g.pivot,private_row g.pivot] at h
      exact h
    | inr j => exact congrFun z j
  rintro ⟨z,h,_⟩
  rw [row_product] at h
  exact ⟨z ∘ Sum.inl,z ∘ Sum.inr,funext fun i ↦ (congrFun h (.inl i)).symm,
    funext fun i ↦ (congrFun h (.inr i)).symm⟩

end GroupOptimization.GeneralDeltaIP.Paper.S6.Charts
