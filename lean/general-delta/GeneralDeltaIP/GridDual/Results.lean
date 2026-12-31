import GeneralDeltaIP.GridDual.Faces

/-! # The smaller grid in the dual

A potential with zero differences is constant. Applied to the face
coefficients on the smaller grid, this proves independence of the face
boundaries using one exterior edge. Applied to the larger grid, it gives
the dimension bound showing that they span the dual.
-/

namespace GroupOptimization.GeneralDeltaIP.Grid

open Module Function Binary Replication

namespace Faces

variable {n : ℕ}

theorem constant {x : Vertex n → ZMod 2} (zero : difference n x = 0) (i j : Fin (n+1)) :
    x (i,j) = x (0,0) := by
  have along : x (i,j) = x (0,j) := by
    induction i using Fin.induction with
    | zero => rfl
    | succ k ih =>
      have eq : x (k.castSucc,j) - x (k.succ,j) = 0 := congrFun zero (.inl (k,j))
      exact (sub_eq_zero.mp eq).symm.trans ih
  refine along.trans ?_
  clear along
  induction j using Fin.induction with
  | zero => rfl
  | succ k ih =>
    have eq : x (0,k.castSucc) - x (0,k.succ) = 0 := congrFun zero (.inr (0,k))
    exact (sub_eq_zero.mp eq).symm.trans ih

theorem nullity (n : ℕ) : finrank (ZMod 2) (LinearMap.ker (difference n)) ≤ 1 := by
  let t : Vertex n → ZMod 2 := fun _ ↦ 1
  have sub : LinearMap.ker (difference n) ≤ Submodule.span (ZMod 2) {t} := by
    intro x hx
    refine Submodule.mem_span_singleton.mpr ⟨x (0,0),?_⟩
    funext ⟨i,j⟩
    simpa [t] using (constant (LinearMap.mem_ker.mp hx) i j).symm
  have ne : t ≠ 0 := fun eq ↦ one_ne_zero (congrFun eq (0,0))
  exact (Submodule.finrank_mono sub).trans_eq (finrank_span_singleton ne)

theorem cycle_inj (n : ℕ) : Injective (cycle (n+1)) := by
  apply LinearMap.ker_eq_bot.mp
  apply bot_unique
  intro x hx
  have zero := LinearMap.mem_ker.mp hx
  have flat : difference n x = 0 := funext fun e ↦
    (value x e).symm.trans (congrFun zero (across e))
  have base : x (0,0) = 0 := (first x).symm.trans (congrFun zero _)
  change x = 0
  exact funext fun ⟨i,j⟩ ↦ (constant flat i j).trans base

theorem basis (n : ℕ) : LinearMap.range (cycle (n+1)) = dual (gradient (n+1)) := by
  apply Submodule.eq_of_le_of_finrank_le perpendicular
  have rank := (difference (n+1)).finrank_range_add_finrank_ker
  rw [finrank_pi] at rank
  have ker := nullity (n+1)
  have duality := finrank_add_finrank_dual (gradient (n+1))
  have sizes : Fintype.card (Edge (n+1)) + 1 =
      Fintype.card (Vertex (n+1)) + Fintype.card (Face (n+1)) := by
    simp only [Edge,Vertex,Face,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin]
    ring
  rw [LinearMap.finrank_range_of_inj (cycle_inj n),finrank_pi]
  unfold gradient at duality ⊢
  omega

end Faces

theorem dualGrid : DualGrid := by
  intro n
  have eq : copies (dual (gradient (n+1))) Faces.across = gradient n := by
    rw [← Faces.basis]
    ext x
    constructor
    · rintro ⟨_,⟨y,rfl⟩,rfl⟩
      exact ⟨y,funext fun e ↦ (Faces.value y e).symm⟩
    rintro ⟨y,rfl⟩
    exact ⟨_,⟨y,rfl⟩,funext fun e ↦ Faces.value y e⟩
  rw [← eq]
  exact Minor.refl.has.read_inj Faces.across_inj

end GroupOptimization.GeneralDeltaIP.Grid
