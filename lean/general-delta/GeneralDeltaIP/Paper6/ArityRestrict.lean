import GeneralDeltaIP.Paper6.AritySections
import GeneralDeltaIP.Paper6.AritySimultaneous

/-! # Exact component restriction without recomputing the local replacements -/

noncomputable section

set_option autoImplicit false

namespace GroupOptimization.GeneralDeltaIP.Paper.S6.Arity.Local.Splice

open Finset Matrix Module Function Polyhedra Binary PortMinor PortSign
open Gain.Reading Stable.Clause
open scoped Classical

variable {I Y : Type} {s t w r : ℕ} {h m n v : I → ℕ}
  {A : Panel Y t h m n} {R : ∀ i, Network (m i) (n i) (v i)}
  {e : Fin t ⊕ Fresh R ≃ Fin s}

variable [Fintype I] [DecidableEq I]

theorem full_of (coherent : ∀ i, (A.block i).Ready)
    (unique : ∀ x, permits A x 0 → x = 0) : LinearIndependent ℚ A.matrix.row := by
  apply Fintype.linearIndependent_iff.mpr
  intro z hz y
  have h : z ᵥ* A.matrix = 0 := by rw [vecMul_eq_sum]; exact hz
  have h0 := unique _ ((prices _ _).mpr ⟨z,rfl,h⟩)
  rcases y with y | ⟨i,a⟩
  · exact congrFun h0 y
  have he : (fun j ↦ z (.inr ⟨i,j⟩)) ᵥ* rat (A.block i).M = 0 := by
    rw [Panel.matrix,vecMul_fromBlocks,h0,zero_vecMul,zero_add] at h
    ext j
    have hj : (z ∘ Sum.inr ᵥ* privateRows A.privatePart) ⟨i,j⟩ = 0 :=
      congrFun h (.inl ⟨i,j⟩)
    rw [readPrivate] at hj
    exact hj
  rw [vecMul_eq_sum] at he
  exact Fintype.linearIndependent_iff.mp (coherent i).full _ he a

namespace Section

variable {u : ℕ} (S : Section A u)

omit [Fintype I] [DecidableEq I] in
theorem zero_extend {x : Fin u → ℚ} (h : permits S.restrict x 0) :
    permits A (S.pad x) 0 := by
  constructor
  · ext y
    rw [price_native]
    by_cases hy : y ∈ S.keepFixed
    · let d : ↥S.keepFixed := ⟨y,hy⟩
      rw [S.inside x (S.restrict_first d),S.inside x (S.restrict_second d),← price_native]
      exact congrFun h.1 d
    rw [S.outside x (fun a he ↦ mt (S.first y a he).mpr hy),
      S.outside x (fun a he ↦ mt (S.second y a he).mpr hy)]
    simp
  intro i
  by_cases hi : i ∈ S.keep
  · let d : ↥S.keep := ⟨i,hi⟩
    have eq : price (S.pad x) ∘ A.labels i = price x ∘ S.restrict.labels d :=
      funext fun j ↦ S.inside x (S.restrict_labels d j)
    rw [eq]
    exact h.2 d
  have eq : price (S.pad x) ∘ A.labels i = 0 :=
    funext fun j ↦ S.outside x (fun a he ↦ mt (S.labels i j a he).mpr hi)
  rw [eq,Raw.permits]
  have zero : pin (0 : Site (m i) → ℚ) = 0 := by ext; simp [pin]
  rw [zero,zero_vecMul,sub_zero]
  exact (Cap.rowSpace _).zero_mem

theorem ready (hd : A.Ready) : S.restrict.Ready := by
  have h : ∀ i, (S.restrict.block i).Ready := fun i ↦ hd.coherent i
  refine ⟨h,S.labels_distinct hd,S.native_simple hd,full_of h ?_⟩
  intro x hx
  have h0 := zero_price hd (S.zero_extend hx)
  exact (S.pad_apply x).symm.trans (by rw [h0]; rfl)

end Section

theorem componentwise : Componentwise := by
  intro I Y _ _ _ t h m n v A R hd ok u S
  exact simultaneous S.restrict (S.keepOutput R) (S.ready hd) (fun i ↦ ok i)

end GroupOptimization.GeneralDeltaIP.Paper.S6.Arity.Local.Splice
