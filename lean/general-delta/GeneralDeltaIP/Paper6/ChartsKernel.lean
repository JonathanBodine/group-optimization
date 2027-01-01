import GeneralDeltaIP.Paper6.ChartsRows

/-! # Free variables and kernel trace coordinates -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Paper.S6.Charts

open Finset Matrix Binary Polyhedra PortSign PortMinor PortMap
open scoped Classical

variable {n p k r : ℕ} {T : Mat ℤ p n} {A : Mat ℤ r n} {e : Fin p ⊕ Fin k ≃ Fin n}

variable {R : Type} [CommRing R]

theorem sections (U : Mat ℤ r n) (e : Fin p ⊕ Fin k ≃ Fin n) (x : Fin n → R) :
    U.map (Int.castRingHom R) *ᵥ x =
    (U.submatrix id (e ∘ Sum.inl)).map (Int.castRingHom R) *ᵥ x ∘ e ∘ Sum.inl +
    (U.submatrix id (e ∘ Sum.inr)).map (Int.castRingHom R) *ᵥ x ∘ e ∘ Sum.inr := by
  funext i
  change (∑ j, (U.map (Int.castRingHom R)) i j * x j) = _
  rw [← e.sum_comp (fun j ↦ (U.map (Int.castRingHom R)) i j * x j),Fintype.sum_sum_type]
  rfl

theorem kernel_product (z : Fin k → R) :
    z ᵥ* (kernel T A e).map (Int.castRingHom R) =
      Sum.elim (Sum.elim (-((T.submatrix id (e ∘ Sum.inr)).map (Int.castRingHom R) *ᵥ z)) z)
        (((increments A).submatrix id (e ∘ Sum.inr)).map (Int.castRingHom R) *ᵥ z) := by
  have eq : (kernel T A e).map (Int.castRingHom R) =
      ((-((T.submatrix id (e ∘ Sum.inr)).map (Int.castRingHom R))ᵀ).fromCols (1 : Mat R k k)).fromCols
        (((increments A).submatrix id (e ∘ Sum.inr)).map (Int.castRingHom R))ᵀ := by
    ext i ((j|j)|j) <;> simp [kernel,Matrix.one_apply]
  rw [eq,vecMul_fromCols,vecMul_fromCols,vecMul_neg,vecMul_one,vecMul_transpose,vecMul_transpose]

theorem cleared (h : Ready T A e) : (increments A).submatrix id (e ∘ Sum.inl) = 0 := by
  have val (i j) : A i (e (.inl j)) = 0 :=
    congrArg (fun B ↦ B i j) h.clear
  ext i j
  simp [increments,val]

theorem kernel_iff (g : Ready T A e) (x : Fin n → R) (q : Fin (r+1) → R) :
    KernelGraph T A x q ↔ ∃! z, z ᵥ* (kernel T A e).map (Int.castRingHom R) = Sum.elim (x ∘ e) q := by
  have idn : (1 : Mat ℤ p p).map (Int.castRingHom R) = 1 := by ext; simp [Matrix.one_apply]
  have nil : (0 : Mat ℤ (r+1) p).map (Int.castRingHom R) = 0 := by ext; simp
  rw [KernelGraph,sections T e,sections (increments A) e,g.pivot,cleared g,idn,nil,
    one_mulVec,zero_mulVec,zero_add,add_eq_zero_iff_eq_neg]
  constructor
  · rintro ⟨a,b⟩
    refine ⟨x ∘ e ∘ Sum.inr,?_,?_⟩
    · dsimp only
      rw [kernel_product,← a,← b]
      funext j
      rcases j with (j|j)
      · cases j <;> rfl
      rfl
    intro z h
    rw [kernel_product] at h
    exact funext fun i ↦ congrFun h (.inl (.inr i))
  rintro ⟨z,h,_⟩
  rw [kernel_product] at h
  have eq : z = x ∘ e ∘ Sum.inr := funext fun i ↦ congrFun h (.inl (.inr i))
  rw [← eq]
  exact ⟨funext fun i ↦ (congrFun h (.inl (.inl i))).symm,
    funext fun i ↦ (congrFun h (.inr i)).symm⟩

end GroupOptimization.GeneralDeltaIP.Paper.S6.Charts
