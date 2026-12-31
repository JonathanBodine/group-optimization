import GeneralDeltaIP.PathSum.Results
import GeneralDeltaIP.PathBalance.Results

/-! # Ordering each series class as the steps of a path -/

namespace GroupOptimization.GeneralDeltaIP.Subdivision

open Binary Relations Replication Interior
open scoped Classical

theorem pathDual : PathDual := pathDual_of_balance pathBalance

theorem enumerate : Enumerate := by
  intro S I _ r onto
  let F (i : I) := {s // r s = i}
  let d (i : I) := Fintype.card (F i) - 1
  have size (i : I) : Fintype.card (F i) = d i + 1 := by
    obtain ⟨s,hs⟩ := onto i
    have : Nonempty (F i) := ⟨⟨s,hs⟩⟩
    exact (Nat.sub_add_cancel (Fintype.card_pos (α := F i))).symm
  let e (i : I) := (Fintype.equivFinOfCardEq (size i)).symm
  refine ⟨d,(Equiv.sigmaCongrRight e).trans (Equiv.sigmaFiberEquiv r),?_⟩
  rintro ⟨i,j⟩
  exact (e i j).property

private theorem dual_equiv {S T : Type} [Fintype S] [Fintype T] (U : Space S) (e : T ≃ S) :
    dual (copies U e) = copies (dual U) e := by
  have pair (x y : Bits S) : read (ZMod 2) e x ⬝ᵥ read (ZMod 2) e y = x ⬝ᵥ y :=
    e.sum_comp (fun i ↦ x i * y i)
  ext z
  constructor
  · intro hz
    have eq : read (ZMod 2) e (z ∘ e.symm) = z := by ext; simp
    refine ⟨_,mem_dual.mpr ?_,eq⟩
    intro x hx
    rw [← pair,eq]
    exact mem_dual.mp hz _ ⟨x,hx,rfl⟩
  rintro ⟨y,hy,rfl⟩
  apply mem_dual.mpr
  rintro _ ⟨x,hx,rfl⟩
  exact (pair x y).trans (mem_dual.mp hy x hx)

theorem realize : Realize := by
  rintro E I V _ _ U a z ⟨S,r,onto,eq⟩
  obtain ⟨d,e,labels⟩ := enumerate r onto
  refine ⟨d,Subtype.val ∘ e,Subtype.val_injective.comp e.injective,?_⟩
  rw [← copies_comp]
  change copies (project U S) e = paths (ZMod 2) a z d
  have same : r ∘ e = Sigma.fst := funext labels
  have h : dual (copies (project U S) e) = dual (paths (ZMod 2) a z d) := by
    rw [dual_equiv,eq,copies_comp,same,pathDual a z d]
  simpa using congrArg dual h

end GroupOptimization.GeneralDeltaIP.Subdivision
