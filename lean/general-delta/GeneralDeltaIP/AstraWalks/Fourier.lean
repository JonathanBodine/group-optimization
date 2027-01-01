import GeneralDeltaIP.AstraWalks.Vanishing
import GeneralDeltaIP.AstraWalks.Multilinear
import GeneralDeltaIP.FlowEquality.Partial

/-! # Character cancellation for every balanced list of supported columns -/

noncomputable section
namespace GroupOptimization.GeneralDeltaIP.AstraWalks.Ports
open GeneralDeltaIP.Flow Signs DirectedPaths Finset Relation
open scoped Classical

variable {V I P : Type} {f : I → Dart V} {p : P → State V}
  {x y z : Node I P} {s : State V} {a b : Place V I P}
  {L : List (Node I P)} {W : List (Place V I P)} {i j : P}

open Equality Wick Pairings Matrix
variable {G : Type} [AddCommGroup G] {γ : Node I P → G} {χ : AddChar G ℂ}
variable {side : P → Bool} {K : Type} [Field K] {ρ : G}

private theorem test_side {U : Type} (s : U → Bool) (L : List U) :
    Test id (L.map s) ↔ Test s L := by
  simp [Test,List.filter_map,Function.comp_def]

private theorem side_counts (side : P → Bool) (U : List P) (n : U.Nodup)
    (g : ℕ) (t : Test side U) (sz : U.length ≤ 4*(g-1)) :
    Even U.length ∧ okay side U.toFinset g := by
  have card (b : P → Bool) : (U.toFinset.filter fun i ↦ b i).card = (U.filter b).length := by
    rw [← List.toFinset_card_of_nodup (n.filter b)]
    congr 1
    ext i
    simp
  have count (L : List P) :
      (L.filter side).length + (L.filter fun i ↦ !side i).length = L.length := by
    induction L with
    | nil => rfl
    | cons x L ih => cases h : side x <;> simp [h] <;> omega
  have e := count U
  unfold Test at t
  unfold okay
  rw [card,card]
  exact ⟨⟨(U.filter side).length,by omega⟩,t,by omega⟩

variable [Fintype I] [Fintype P]

theorem skew_responseAt (f : I → Dart V) (p : P → State V) (γ : Node I P → G) (χ : AddChar G ℂ) :
    (responseAt f p γ χ)ᵀ = -responseAt f p γ χ := by
  have h := skew_inverse (T f p γ χ) (generic_skew (dirs f p) (twist (toll f p γ) χ))
    (unit_T f p γ χ)
  exact congrArg (fun M ↦ M.submatrix leaf leaf) h

theorem as_bilinear (A : Matrix P P K) (h : Aᵀ = -A) : Skew (pairing (bilinear A)) := by
  intro x y
  change x ⬝ᵥ A *ᵥ y = -(y ⬝ᵥ A *ᵥ x)
  rw [dotProduct_mulVec,← mulVec_transpose,h,neg_mulVec,neg_dotProduct,dotProduct_comm]

theorem fourier : Fourier := by
  intro V I P G _ _ _ _ f p γ side ρ zero miss L l U t sz
  let allow := fun X : List Bool ↦ Test id X ∧ X.length ≤ 4*(Fintype.card G-1)
  let a := fun χ : AddChar G ℂ ↦ char _ _ χ (-ρ) * pf (fun x y ↦ T f p γ χ x y) L
  refine extend_tests (B := responseAt f p γ) (fun χ ↦ as_bilinear _ (skew_responseAt _ _ _ _))
    a allow ?_ U ⟨(test_side _ _).mpr t,by simpa⟩
  intro R n r
  obtain ⟨e,o⟩ := side_counts side R n (Fintype.card G) ((test_side _ _).mp r.1)
    (by simpa using r.2)
  exact on_standard zero miss l R n e o

end GroupOptimization.GeneralDeltaIP.AstraWalks.Ports
