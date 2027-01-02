import GroupOptimization.DeltaModularIP.CutTheoremForSignedGraphs.CharacterSumsOfPfaffiansHelpers
import GroupOptimization.DeltaModularIP.CutTheoremForSignedGraphs.DeletingObjects

noncomputable section

namespace GroupOptimization.DeltaModularIP.Cut

open Matrix Module
open scoped Classical

variable {V E R G I J K : Type}

/-! ## Statements -/

open PortGraph
open DirectedPaths
open Shared.Flow
open private extendDerivation from GroupOptimization.EP.CharacterCut
open private GainGraphs.independent_column_selection from GroupOptimization.EP.CharacterCut

theorem rankStableGraph_aux_rank {U : Type} [Field K] [Fintype J] [Fintype U] {M : Set I}
    (A B : Matrix J U (Functions I K))
    (h : ∀ i j, rationalFunctions_aux_rel M (A i j) (B i j)) : B.rank ≤ A.rank := by
  let n := B.rank
  obtain ⟨u,hu⟩ := GainGraphs.independent_column_selection n (fun _ ↦ B) (fun _ ↦ le_rfl)
  let C := (B.submatrix id u)ᵀ
  have hC : n ≤ C.rank := by
    have hi : LinearIndependent (Functions I K) C.row := hu
    simpa using hi.rank_matrix.ge
  obtain ⟨v,hv⟩ := GainGraphs.independent_column_selection n (fun _ ↦ C) (fun _ ↦ hC)
  have det : (B.submatrix v u).det ≠ 0 :=
    ((Matrix.isUnit_iff_isUnit_det _).mp (Matrix.linearIndependent_row_iff_isUnit.mp hv)).ne_zero
  have det' := rationalFunctions_aux_lift (deletingObjects_aux_det
    (A := A.submatrix v u) (B := B.submatrix v u) (fun i j ↦ h _ _)).1 det
  have eq := Matrix.rank_of_isUnit _ ((Matrix.isUnit_iff_isUnit_det _).mpr
    (isUnit_iff_ne_zero.mpr det'))
  rw [Fintype.card_fin] at eq
  exact eq.ge.trans (A.rank_submatrix_le v u)

theorem variationIdentity_aux_inverse [Fintype I] [DecidableEq I]
    {F : Type} [Field F] [Field K] [Algebra F K] [Algebra ℂ K]
    (A : Matrix I I F) (unit : IsUnit A.det) (sk : (A⁻¹)ᵀ = - A⁻¹)
    (d : Derivation ℂ K K) (x y : I → K)
    (der : (overField K A).map d = wedge x y) :
    (overField K A⁻¹).map d = wedge (overField K A⁻¹ *ᵥ x) (overField K A⁻¹ *ᵥ y) := by
  let a := algebraMap F K
  have eq : (overField K A)⁻¹ = overField K A⁻¹ := by
    apply Matrix.inv_eq_right_inv
    rw [overField,overField,← Matrix.map_mul,A.mul_nonsing_inv unit,
      Matrix.map_one _ (map_zero _) (map_one _)]
  have u : IsUnit (overField K A).det := by
    change IsUnit (a.mapMatrix A).det
    rw [← a.map_det]
    exact unit.map a
  have t : (overField K A⁻¹)ᵀ = -overField K A⁻¹ := by
    change ((A⁻¹)ᵀ).map a = _
    rw [sk,Matrix.map_neg _ (map_neg a)]
    rfl
  have mul (z : I → K) : z ᵥ* overField K A⁻¹ = -(overField K A⁻¹ *ᵥ z) := by
    rw [← mulVec_transpose,t,neg_mulVec]
  have out := Equality.derive_inv d _ u
  rw [eq,der] at out
  rw [out]
  simp only [wedge,Matrix.mul_sub,Matrix.sub_mul,mul_vecMulVec,vecMulVec_mul,mul,
    vecMulVec_neg,neg_sub_neg,neg_sub]

theorem variationIdentity_aux_link [AddCommGroup G] (H : PortGraph V E R G)
    (a : H.Link) :
    ∃ d : Derivation ℂ H.𝔽 H.𝔽, (∀ f, d f = diff a f) ∧ ∀ χ : AddChar G ℂ, (H.T χ).map d =
      wedge (algebraMap ℂ H.𝔽 (χ (H.linkLabel a)) • (Pi.single a.val.1 1 : Node E R → H.𝔽))
        (Pi.single a.val.2 1) := by
  obtain ⟨d,eq,hd⟩ := rationalFunctions_aux_diff (K := ℂ) a
  refine ⟨d,eq,fun χ ↦ ?_⟩
  let c := fun b : H.Link ↦ algebraMap ℂ H.𝔽 (χ (H.linkLabel b))
  have ent (b : H.Link) : d (c b * z ℂ b) = if b = a then c a else 0 := by
    by_cases h : b = a
    · subst b
      simp [c,Derivation.leibniz,hd]
    · simp [c,Derivation.leibniz,hd,h,Ne.symm h]
  have step (i j : Node E R) : d (H.T χ i j) =
      (if (i,j) = a.val then c a else 0) - (if (j,i) = a.val then c a else 0) := by
    have ofeq {x y : Node E R} (h : (x,y) = a.val) : H.IsLink x y := by
      have ha := a.property
      rw [← h] at ha
      exact ha
    unfold T
    simp only [Matrix.of_apply]
    split
    · rename_i h
      have ne : (j,i) ≠ a.val := fun e ↦ characterSumsOfPfaffians_aux_asymm H _ _ h (ofeq e)
      rw [ent ⟨(i,j),h⟩,ite_eq_right ne,sub_zero]
      simp [Subtype.ext_iff]
    · rename_i h
      have ne : (i,j) ≠ a.val := mt ofeq h
      rw [ite_eq_right ne,zero_sub]
      split
      · rename_i g
        rw [map_neg,ent ⟨(j,i),g⟩]
        simp [Subtype.ext_iff]
      · rename_i g
        rw [ite_eq_right (mt ofeq g),map_zero,neg_zero]
  ext i j
  rw [Matrix.map_apply,step]
  have e (u v : Node E R) : (u,v) = a.val ↔ u = a.val.1 ∧ v = a.val.2 :=
    Prod.ext_iff
  simp only [wedge,Matrix.sub_apply,vecMulVec_apply,Pi.smul_apply,smul_eq_mul,Pi.single_apply,
    e,ite_and,mul_ite,ite_mul,mul_one,one_mul,mul_zero,zero_mul,c]
  split_ifs <;> rfl

section

variable [AddCommGroup G] [Fintype E] [Fintype R]
  (H : PortGraph V E R G) (ψ : AddChar G ℂ) (ω : ℂˣ)

theorem rankStableGraph_aux_entry (O : Set (Object E R))
    (i j : {f : R // Sum.inr f ∉ O}) :
    let d := fun f ↦ algebraMap ℂ H.𝔽 (if f ∈ H.A then ↑ω else ↑ω⁻¹)
    H.YAfter ψ ω O i j = H.ΨAfter 1 O i j - d i.val * H.ΨAfter ψ O i j * d j.val := by
  let d := fun f ↦ algebraMap ℂ H.𝔽 (if f ∈ H.A then ↑ω else ↑ω⁻¹)
  let k : {f : R // Sum.inr f ∉ O} → R := Subtype.val
  have e : (H.S ω).submatrix k k = Matrix.diagonal (d ∘ k) := by
    ext x y
    simp [S,Matrix.diagonal_apply,d,k,Subtype.val_inj]
  unfold YAfter
  dsimp only
  rw [e,Matrix.sub_apply,Matrix.mul_diagonal,Matrix.diagonal_mul]
  rfl

variable [Fintype V] [Fintype G]

theorem variationIdentity_aux_skew :
    (H.Y ψ ω)ᵀ = - H.Y ψ ω := by
  have sk (χ : AddChar G ℂ) : (H.Ψ χ)ᵀ = -H.Ψ χ := by
    rw [Ψ,transpose_submatrix,(characterSumsOfPfaffians_aux_inverse H χ).2]
    rfl
  simp only [Y,transpose_sub,transpose_mul,sk,S,diagonal_transpose,Matrix.mul_neg,
    Matrix.neg_mul,Matrix.mul_assoc,neg_sub_neg,neg_sub]

end

section

open Finset
open private Equality.walk_of from GroupOptimization.DeltaModularIP.Shared.Flow.EqualityFence

def differenceOfBoundedRank_aux_graph (H : PortGraph V E R G) :
    Digraph (WalkVertex V E R) := ⟨H.Arc⟩

def differenceOfBoundedRank_aux_sources [Fintype R] (L : Set R) :
    Finset (WalkVertex V E R) := univ.image (fun x : L ↦ Sum.inl (mate (leaf x.val)))

def differenceOfBoundedRank_aux_removed [Fintype E] [Fintype R] (O : Set (Object E R)) :
    Finset (WalkVertex V E R) :=
  (univ.filter (fun x : Node E R ↦ x.1 ∈ O)).image Sum.inl

theorem differenceOfBoundedRank_aux_out [Fintype E] [Fintype R] (O : Set (Object E R))
    (v : WalkVertex V E R) : v ∉ differenceOfBoundedRank_aux_removed O ↔
      Retained O ∅ v := by
  cases v <;> simp [differenceOfBoundedRank_aux_removed,Retained]

variable [Fintype V] [Fintype E] [Fintype R] [AddCommGroup G] [Fintype G]
    (H : PortGraph V E R G)

abbrev differenceOfBoundedRank_aux_reach (L : Set R) (O : Set (Object E R)) :=
  Equality.Access (differenceOfBoundedRank_aux_graph H) (differenceOfBoundedRank_aux_sources L)
    (differenceOfBoundedRank_aux_removed O)

omit [Fintype V] [AddCommGroup G] [Fintype G] in
theorem differenceOfBoundedRank_aux_path (L : Set R) (O : Set (Object E R))
    (x : Node E R) (h : differenceOfBoundedRank_aux_reach H L O (.inl x)) :
    ∃ π, H.Path ((mate ∘ leaf) '' L) {x} π ∧ ∀ y ∈ nodes π, y.1 ∉ O := by
  obtain ⟨s,hs,w⟩ := Equality.walk_of h
  obtain ⟨i,_,rfl⟩ := mem_image.mp hs
  obtain ⟨p,ps,pf,po⟩ := walkAvoiding_simple w
  refine ⟨p.verts,⟨⟨p.nonempty,p.chain⟩,p.nodup,⟨_,⟨i.val,i.property,rfl⟩,
    (List.head?_eq_some_head p.nonempty).trans (congrArg some ps)⟩,x,rfl,
    (List.getLast?_eq_getLast_of_ne_nil p.nonempty).trans (congrArg some pf)⟩,?_⟩
  exact fun y hy ↦ (differenceOfBoundedRank_aux_out O (.inl y)).mp (po _ hy)

omit [Fintype V] [AddCommGroup G] [Fintype G] in
theorem differenceOfBoundedRank_aux_step (L : Set R) (O : Set (Object E R))
    {x y : Node E R} (a : differenceOfBoundedRank_aux_reach H L O (.inl x))
    (h : H.Turn x (mate y)) (m : y.1 ∉ O) :
    differenceOfBoundedRank_aux_reach H L O (.inl y) := by
  have b := a.step (v := .inr (H.vertex x,-H.sign x))
    ((walkDigraph_aux_out H _ _).mpr ⟨h.1,rfl⟩)
    ((differenceOfBoundedRank_aux_out O _).mpr (by simp [Retained]))
  exact b.step ((walkDigraph_aux_in H _ _).mpr
    ⟨h.2.1,by rw [h.2.2.1,h.2.2.2,neg_neg]⟩) ((differenceOfBoundedRank_aux_out O _).mpr m)

omit [Fintype V] [AddCommGroup G] [Fintype G] in
theorem differenceOfBoundedRank_aux_both (L : Set R) (O : Set (Object E R))
    {w : List (Node E R)} (hw : H.Survives O w)
    {f g : R} (hf : w.head? = some (mate (leaf f))) (hg : w.getLast? = some (leaf g)) :
    (f ∈ L → ∀ x ∈ w, differenceOfBoundedRank_aux_reach H L O (.inl x)) ∧
    (g ∈ L → ∀ x ∈ w, differenceOfBoundedRank_aux_reach H L O (.inl (mate x))) := by
  have ch : w.IsChain (fun x y ↦ H.Turn x (mate y) ∧ x.1 ∉ O ∧ y.1 ∉ O) :=
    hw.1.2.2.imp_of_mem_imp fun x y hx hy t ↦ ⟨t,hw.2 x hx,hw.2 y hy⟩
  constructor
  · intro mem
    apply ch.induction (fun x ↦ differenceOfBoundedRank_aux_reach H L O (.inl x)) w
    · exact fun _ _ e a ↦ differenceOfBoundedRank_aux_step H L O a e.1 e.2.2
    intro ne
    rw [List.head?_eq_some_head ne] at hf
    exact .start (mem_image.mpr ⟨⟨f,mem⟩,mem_univ _,congrArg Sum.inl (Option.some.inj hf).symm⟩)
      ((differenceOfBoundedRank_aux_out O _).mpr (hw.2 _ (List.head_mem _)))
  intro mem
  apply ch.backwards_induction (fun x ↦ differenceOfBoundedRank_aux_reach H L O (.inl (mate x))) w
  · intro x y e b
    refine differenceOfBoundedRank_aux_step H L O b ?_ e.2.1
    rw [walkDigraph_aux_mate]
    exact ⟨e.1.2.1,e.1.1,e.1.2.2.1.symm,by rw [e.1.2.2.2,neg_neg]⟩
  intro ne
  rw [List.getLast?_eq_getLast_of_ne_nil ne] at hg
  exact .start (mem_image.mpr ⟨⟨g,mem⟩,mem_univ _,by rw [Option.some.inj hg]⟩)
    ((differenceOfBoundedRank_aux_out O _).mpr (hw.2 (w.getLast ne) (List.getLast_mem ne)))

theorem differenceOfBoundedRank_aux_transfer (ψ : AddChar G ℂ) (ω : ℂˣ)
    (O : Set (Object E R)) (M : Matrix R R H.𝔽)
    (agree : ∀ i j : {f : R // Sum.inr f ∉ O}, M i.val j.val = H.Y ψ ω i.val j.val ∨
      (M i.val j.val = 0 ∧ H.YAfter ψ ω O i j = 0)) :
    (H.YAfter ψ ω O).rank ≤ M.rank := by
  let k : {f : R // Sum.inr f ∉ O} → R := Subtype.val
  refine le_trans ?_ (M.rank_submatrix_le k k)
  apply rankStableGraph_aux_rank (M := H.incidentTransitions O)
  intro i j
  rw [Matrix.submatrix_apply]
  rcases agree i j with h | ⟨e,z⟩
  · have a (χ : AddChar G ℂ) : rationalFunctions_aux_rel (H.incidentTransitions O)
        (H.Ψ χ (k i) (k j)) (H.ΨAfter χ O i j) := by
      obtain ⟨reg,eq,_⟩ := deletingObjects H O χ
      obtain ⟨p,q,hq,hp⟩ := reg (leaf (k i)) (leaf (k j))
      exact ⟨p,q,hq,hp,(eq (keptLeaf O i) (keptLeaf O j)).symm.trans
        (rationalFunctions_aux_value hq hp)⟩
    unfold k
    rw [h,rankStableGraph_aux_entry,Y,S,Matrix.sub_apply,
        Matrix.mul_diagonal,Matrix.diagonal_mul,sub_eq_add_neg,sub_eq_add_neg]
    exact rationalFunctions_aux_add (a 1) (rationalFunctions_aux_neg (rationalFunctions_aux_mul
      (rationalFunctions_aux_mul (rationalFunctions_aux_const _ _) (a ψ))
      (rationalFunctions_aux_const _ _)))
  unfold k
  rw [e,z]
  simpa only [map_zero] using rationalFunctions_aux_const (H.incidentTransitions O) (0 : ℂ)

end
end GroupOptimization.DeltaModularIP.Cut
end
