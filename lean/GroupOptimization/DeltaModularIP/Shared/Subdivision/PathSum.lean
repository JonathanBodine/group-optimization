import GroupOptimization.DeltaModularIP.Shared.Replication.Read
import GroupOptimization.DeltaModularIP.Shared.Subdivision.PathBalance

/-! # Summing a tension along each subdivided edge -/

namespace GroupOptimization.DeltaModularIP.Shared.Subdivision

open Binary Replication Finset

theorem pathSum :
    open Matrix Module Function Cap Saturation in
    open scoped Classical in
    open Relations Interior in
    ∀ {I V K : Type} [Field K] (a z : I → V) (d : I → ℕ)
      (x : Nodes V d → K) (i : I),
      ∑ j, diff K (source a d) (target z d) x ⟨i,j⟩ =
        x (Sum.inl (z i)) - x (Sum.inl (a i)) := by
  intro I V K _ a z d x i
  let u (j : Fin (d i + 1)) := x (target z d ⟨i,j⟩)
  let v (j : Fin (d i + 1)) := x (source a d ⟨i,j⟩)
  change ∑ j, (u j - v j) = _
  rw [sum_sub_distrib,Fin.sum_univ_castSucc u,Fin.sum_univ_succ v]
  simp only [u,v,target,source,Fin.lastCases_castSucc,Fin.lastCases_last,
    Fin.cases_zero,Fin.cases_succ]
  abel

private theorem pair {I V K : Type} [Field K] [Fintype I] (a z : I → V) (d : I → ℕ)
    (x : Nodes V d → K) (y : I → K) :
    diff K (source a d) (target z d) x ⬝ᵥ read K Sigma.fst y =
      diff K a z (x ∘ Sum.inl) ⬝ᵥ y := by
  rw [dotProduct,Fintype.sum_sigma]
  refine sum_congr rfl fun i _ ↦ ?_
  simp only [read_apply,← sum_mul]
  exact congrArg (· * y i) (pathSum a z d x i)

theorem pathDual_of_balance (balance : (
    open Matrix Module Function Cap Saturation in
    open scoped Classical in
    open Relations Interior in
    ∀ {I V K : Type} [Field K] [Fintype I] (a z : I → V) (d : I → ℕ)
      (y : Steps d → K), y ∈ dual (paths K a z d) →
      ∀ i j, y ⟨i,j⟩ = y ⟨i,0⟩)) :
    open Matrix Module Function Cap Saturation in
    open scoped Classical in
    open Relations Interior in
    ∀ {I V K : Type} [Field K] [Fintype I] (a z : I → V) (d : I → ℕ),
      dual (paths K a z d) = copies (dual (tension K a z)) Sigma.fst := by
  intro I V K _ _ a z d
  ext w
  constructor
  · intro hw
    let y (i : I) := w ⟨i,0⟩
    have eq : read K Sigma.fst y = w := funext fun ⟨i,j⟩ ↦ (balance a z d w hw i j).symm
    refine mem_copies.mpr ⟨y,mem_dual.mpr ?_,eq⟩
    rintro _ ⟨x,rfl⟩
    let u : Nodes V d → K := Sum.elim x 0
    change diff K a z (u ∘ Sum.inl) ⬝ᵥ y = 0
    rw [← pair a z d,eq]
    exact mem_dual.mp hw _ ⟨u,rfl⟩
  rintro ⟨y,hy,rfl⟩
  apply mem_dual.mpr
  rintro _ ⟨x,rfl⟩
  rw [pair]
  exact mem_dual.mp hy _ ⟨x ∘ Sum.inl,rfl⟩

end GroupOptimization.DeltaModularIP.Shared.Subdivision

/-! # Ordering each series class as the steps of a path -/

namespace GroupOptimization.DeltaModularIP.Shared.Subdivision

open Binary Relations Replication Interior
open scoped Classical

theorem pathDual :
    open Finset Matrix Module Function Cap Saturation in
    ∀ {I V K : Type} [Field K] [Fintype I] (a z : I → V) (d : I → ℕ),
      dual (paths K a z d) = copies (dual (tension K a z)) Sigma.fst := pathDual_of_balance pathBalance

theorem enumerate :
    open Finset Matrix Module Function Cap Saturation in
    ∀ {S I : Type} [Fintype S] (r : S → I), Surjective r →
      ∃ (d : I → ℕ) (e : Steps d ≃ S), ∀ i, r (e i) = i.1 := by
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

theorem realize :
    open Finset Matrix Module Function Cap Saturation in
    ∀ {E I V : Type} [Fintype E] [Fintype I] (U : Space E) (a z : I → V),
      Series U (tension (ZMod 2) a z) → On U a z := by
  rintro E I V _ _ U a z ⟨S,r,onto,eq⟩
  obtain ⟨d,e,labels⟩ := enumerate r onto
  refine ⟨d,Subtype.val ∘ e,Subtype.val_injective.comp e.injective,?_⟩
  rw [← copies_comp]
  change copies (project U S) e = paths (ZMod 2) a z d
  have same : r ∘ e = Sigma.fst := funext labels
  have h : dual (copies (project U S) e) = dual (paths (ZMod 2) a z d) := by
    rw [dual_equiv,eq,copies_comp,same,pathDual a z d]
  simpa using congrArg dual h

end GroupOptimization.DeltaModularIP.Shared.Subdivision
