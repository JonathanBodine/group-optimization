import GeneralDeltaChallenges.GridReduction
import GeneralDeltaIP.GridTransfer.Minor

/-! # Duals of represented minors

A bijective change of the surviving labels preserves the dot product.
This extends duality for coordinate minors to minors up to relabelling.
-/

namespace GroupOptimization.GeneralDeltaIP

open Binary Replication

variable {E F : Type} [Fintype E] [Fintype F]

private theorem dual_relabel {K : Type} [Field K] (U : Submodule K (E → K)) (e : F ≃ E) :
    copies (dual U) e = dual (copies U e) := by
  have dot (x y : E → K) : read K e x ⬝ᵥ read K e y = x ⬝ᵥ y :=
    e.sum_comp (fun i ↦ x i * y i)
  ext z
  constructor
  · rintro ⟨y,hy,rfl⟩
    apply mem_dual.mpr
    rintro _ ⟨x,hx,rfl⟩
    exact (dot x y).trans (mem_dual.mp hy x hx)
  intro hz
  have eq : read K e (z ∘ e.symm) = z := funext fun i ↦ congrArg z (e.symm_apply_apply i)
  refine ⟨_,mem_dual.mpr ?_,eq⟩
  intro x hx
  rw [← dot,eq]
  exact mem_dual.mp hz _ ⟨x,hx,rfl⟩

theorem HasMinor.dual {K : Type} [Field K] {U : Submodule K (E → K)}
    {V : Submodule K (F → K)} (h : HasMinor U V) :
    HasMinor (Binary.dual U) (Binary.dual V) := by
  obtain ⟨I,W,m,e,rfl⟩ := h
  let _ := Fintype.ofEquiv F e
  exact ⟨_,_,m.dual,e,dual_relabel W e⟩

namespace Grid

variable {n : ℕ} {U : Submodule (ZMod 2) (E → ZMod 2)}
    {V : Submodule (ZMod 2) (F → ZMod 2)}

theorem OmitBoth.dual (h : OmitBoth n U) : OmitBoth n (Binary.dual U) :=
  ⟨h.2,by rw [dual_dual]; exact h.1⟩

theorem OmitBoth.hasMinor (h : OmitBoth n U) (m : HasMinor U V) : OmitBoth n V :=
  ⟨fun g ↦ h.1 (m.trans g),fun g ↦ h.2 (m.dual.trans g)⟩

theorem OmitBoth.minor (h : OmitBoth n U) (m : Minor U V) : OmitBoth n V :=
  h.hasMinor m.has

end Grid

end GroupOptimization.GeneralDeltaIP
