import GeneralDeltaIP.AstraWalks.Specialize

/-! # Rank under specialization of matrices over a subring -/

noncomputable section
namespace GroupOptimization.GeneralDeltaIP.AstraWalks.Ports
open GeneralDeltaIP.Flow Signs DirectedPaths Finset Relation
open scoped Classical

variable {V I P : Type} {f : I → Dart V} {p : P → State V}
  {x y z : Node I P} {s : State V} {a b : Place V I P}
  {L : List (Node I P)} {W : List (Place V I P)} {i j : P}

open Equality Wick Pairings Matrix
variable {G : Type} [AddCommGroup G] {γ : Node I P → G} {χ : AddChar G ℂ}
open Rational
variable {O : Finset (I ⊕ P)}

open Module

variable {U W K : Type} [Field K] [Fintype U] [Fintype W]

omit [Fintype U] in
theorem rankColumns (A : Matrix U W K) :
    ∃ t : Fin A.rank → W, (A.submatrix id t).rank = A.rank ∧
      LinearIndependent K (A.submatrix id t).col := by
  obtain ⟨J,g,inj,span,ind⟩ := exists_linearIndependent' K A.col
  let _ : Finite J := Finite.of_injective g inj
  let _ := Fintype.ofFinite J
  have size : A.rank = Fintype.card J := by
    rw [rank_eq_finrank_span_cols,← span,finrank_span_eq_card ind]
  let e := Fintype.equivOfCardEq (show Fintype.card (Fin A.rank) = Fintype.card J by
    rw [Fintype.card_fin,size])
  have l : LinearIndependent K (A.submatrix id (g ∘ e)).col := ind.comp _ e.injective
  exact ⟨_,by rw [rank_eq_finrank_span_cols,finrank_span_eq_card l,Fintype.card_fin],l⟩

theorem witnessRank (A : Matrix U W K) :
    ∃ (r : Fin A.rank → U) (c : Fin A.rank → W), (A.submatrix r c).det ≠ 0 := by
  obtain ⟨c,h,_⟩ := rankColumns A
  have w := rankColumns (A.submatrix id c)ᵀ
  rw [rank_transpose,h] at w
  obtain ⟨r,_,l⟩ := w
  refine ⟨r,c,?_⟩
  rw [← det_transpose,Ne,← exists_mulVec_eq_zero_iff]
  rintro ⟨x,n,e⟩
  have inj : Function.Injective (A.submatrix r c)ᵀ.mulVec := mulVec_injective_iff.mpr l
  exact n (inj (e.trans (mulVec_zero _).symm))

theorem rankEval {R : Type} [CommRing R] (a b : R →+* K) (inj : Function.Injective a)
    (A : Matrix U W R) : (A.map b).rank ≤ (A.map a).rank := by
  obtain ⟨r,c,n⟩ := witnessRank (A.map b)
  have m : (A.submatrix r c).det ≠ 0 := by
    intro z
    apply n
    exact (b.map_det (A.submatrix r c)).symm.trans (by rw [z,map_zero])
  have t : ((A.map a).submatrix r c).det ≠ 0 :=
    (a.map_det (A.submatrix r c)) ▸ (map_ne_zero_iff _ inj).mpr m
  have e := rank_of_isUnit _ ((isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr t))
  rw [Fintype.card_fin] at e
  exact e.ge.trans (rank_submatrix_le _ _ _)

end GroupOptimization.GeneralDeltaIP.AstraWalks.Ports