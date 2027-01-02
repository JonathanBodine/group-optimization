import GroupOptimization.DeltaModularIP.CutTheoremForSignedGraphs.MatrixOfObjectHelpers
import GroupOptimization.DeltaModularIP.CutTheoremForSignedGraphs.VariationIdentity
import GroupOptimization.DeltaModularIP.CutTheoremForSignedGraphs.WedgesModuloImage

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

section

variable [Field K]

private theorem matrixOfObject_aux_unique [Fintype I] (Y : Matrix I I K)
    (P Q : Matrix I (Fin 2) K)
    (ind : LinearIndependent K (fun i ↦ bar Y (P.col i))) (M N : Matrix (Fin 2) (Fin 2) K)
    (hM : ∀ i, (Q - P * M).col i ∈ Equality.space Y)
    (hN : ∀ i, (Q - P * N).col i ∈ Equality.space Y) : M = N := by
  have eq (A : Matrix (Fin 2) (Fin 2) K) (i) (h : (Q - P * A).col i ∈ Equality.space Y) :
      bar Y (Q.col i) = ∑ j, A j i • bar Y (P.col j) := by
    rw [← matrixOfObject_aux_mul,← sub_eq_zero,← map_sub]
    exact (Submodule.Quotient.mk_eq_zero _).mpr h
  ext i j
  apply sub_eq_zero.mp
  apply Fintype.linearIndependent_iff.mp ind (fun k ↦ M k j - N k j) _ i
  simp only [sub_smul,Finset.sum_sub_distrib,← eq M j (hM j),← eq N j (hN j),sub_self]

end

private theorem matrixOfObject_aux_dcol [Fintype I] [Field K] [Algebra ℂ K]
    (d : Derivation ℂ K K) (A : Matrix I I K) (f : J → I) (s : J → K)
    (ds : ∀ j, d (s j) = 0) (B : Matrix J I K) (h : ∀ i j, B i j = s i * A (f i) j)
    (x y : I → K) (der : A.map d = wedge (A *ᵥ x) (A *ᵥ y)) (i : I) :
    (B.map d).col i ∈ Equality.plane K (B *ᵥ x) (B *ᵥ y) := by
  have ev (v : I → K) (j) : (B *ᵥ v) j = s j * (A *ᵥ v) (f j) := by
    simp only [mulVec,dotProduct,h,Finset.mul_sum,mul_assoc]
  apply Equality.plane_mem.mpr
  refine ⟨(A *ᵥ y) i,-(A *ᵥ x) i,?_⟩
  ext j
  have entry := congrArg (fun C ↦ C (f j) i) der
  simp only [Matrix.map_apply,wedge,Matrix.sub_apply,vecMulVec_apply] at entry
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,ev,Matrix.col_apply,Matrix.map_apply,
    h,Derivation.leibniz,ds,entry]
  ring

private theorem matrixOfObject_aux_der [Fintype V] [Fintype E] [Fintype R]
    [AddCommGroup G] [Fintype G] (H : PortGraph V E R G) (ψ : AddChar G ℂ) (ω : ℂˣ)
    [Field K] [Algebra ℂ K] [Algebra H.𝔽 K] [IsScalarTower ℂ H.𝔽 K] (d : H.Variation ψ K)
    (o : Object E R) (M : Matrix (Fin 2) (Fin 2) H.𝔽) (U : Matrix R (Fin 2) H.𝔽)
    (rep : atObject (H.Q ψ ω) o = atObject H.P o * M + H.Y ψ ω * U) :
    let P := overField K H.P
    let Q := overField K (H.Q ψ ω)
    let pr := bar (overField K (H.Y ψ ω))
    ∀ i, pr ((atObject P o * (overField K M).map d.D).col i) ∈
      Submodule.span K {pr (P *ᵥ d.a₁), pr (P *ᵥ d.a₂), pr (Q *ᵥ d.a₁'), pr (Q *ᵥ d.a₂')} := by
  intro P Q pr i
  let Y := overField K (H.Y ψ ω)
  let S := (Submodule.span K {pr (P *ᵥ d.a₁), pr (P *ᵥ d.a₂),
    pr (Q *ᵥ d.a₁'), pr (Q *ᵥ d.a₂')}).comap pr
  have left : Equality.plane K (P *ᵥ d.a₁) (P *ᵥ d.a₂) ≤ S :=
    Equality.plane_le (Submodule.subset_span (by simp)) (Submodule.subset_span (by simp))
  have right : Equality.plane K (Q *ᵥ d.a₁') (Q *ᵥ d.a₂') ≤ S :=
    Equality.plane_le (Submodule.subset_span (by simp)) (Submodule.subset_span (by simp))
  have cols (χ : AddChar G ℂ) (x y : Node E R → K)
      (h : (overField K (H.T χ)).map d.D = wedge x y) :=
    variationIdentity_aux_inverse (H.T χ) (characterSumsOfPfaffians_aux_inverse H χ).1
      (characterSumsOfPfaffians_aux_inverse H χ).2 d.D x y h
  have cp (j) : (P.map d.D).col j ∈ S :=
    left (matrixOfObject_aux_dcol d.D _ leaf (fun _ ↦ 1) (by simp) P
      (fun _ _ ↦ (one_mul _).symm) _ _ (cols _ _ _ d.trivial) j)
  let s := fun f ↦ algebraMap ℂ K (if f ∈ H.A then ↑ω else (↑ω⁻¹ : ℂ))
  have cq (j) : (Q.map d.D).col j ∈ S :=
    right (matrixOfObject_aux_dcol d.D _ leaf s (by simp [s]) Q
      (by intros; simp [Q,PortGraph.Q,overField,PortGraph.S,s,
        ← IsScalarTower.algebraMap_apply ℂ H.𝔽 K]) _ _ (cols _ _ _ d.twisted) j)
  have cy (v) : Y.map d.D *ᵥ v ∈ S := by
    rw [show Y = overField K (H.Y ψ ω) from rfl,variationIdentity_aux_derive,sub_mulVec]
    exact S.sub_mem (left (Equality.wedge_in _ _ _)) (right (Equality.wedge_in _ _ _))
  have range : Equality.space Y ≤ S := by
    intro u hu
    apply Submodule.mem_comap.mpr
    rw [show pr u = 0 from (Submodule.Quotient.mk_eq_zero _).mpr hu]
    exact Submodule.zero_mem _
  have lifted : atObject Q o = atObject P o * overField K M + Y * overField K U := by
    have e := congrArg (overField K) rep
    simp only [overField,Matrix.map_add _ (map_add _),Matrix.map_mul] at e
    exact e
  have eq := congrArg (fun A ↦ A.map d.D) lifted
  rw [Matrix.map_add _ (map_add _),Equality.derive_mul,Equality.derive_mul] at eq
  have hit : ((atObject Q o).map d.D).col i ∈ S := cq (![(o,false),(o,true)] i)
  rw [eq,Matrix.col_add,Pi.add_apply,Matrix.col_add,Pi.add_apply,Matrix.col_add,Pi.add_apply] at hit
  have dp : Equality.space ((atObject P o).map d.D) ≤ S :=
    Equality.space_le _ (fun j ↦ cp (![(o,false),(o,true)] j))
  exact (S.add_mem_iff_right (dp (show _ ∈ Equality.space ((atObject P o).map d.D) from
    ⟨(overField K M).col i,rfl⟩))).mp ((S.add_mem_iff_left
      (S.add_mem (cy ((overField K U).col i)) (range ⟨((overField K U).map d.D).col i,rfl⟩))).mp hit)

/-- Lemma I.20 (The matrix of an object). After any object deletions from H°, each independent o has
a unique Θₒ with Qₒ = Pₒ Θₒ modulo im Y, and det Θₒ = 1. For ∂ as in I.19, the columns of P̄ₒ ∂Θₒ
lie in the intersection of the object plane 𝒫ₒ and the span of the projections of Pa₁, Pa₂, Qa′₁
and Qa′₂. For this ∂, at most four objects in any jointly independent family have ∂Θₒ ≠ 0. -/
theorem matrixOfObject [Fintype V] [Fintype E] [Fintype R] [AddCommGroup G] [Fintype G]
    (H : PortGraph V E R G) (q : ℕ) (hq : H.PackingAtMost q) (hG : 2 ≤ Fintype.card G)
    (ρ : G) (hρ : H.Missing ρ) (ψ : AddChar G ℂ) (hψ : ψ ≠ 1)
    (ω : ℂˣ) (hY : (H.Y ψ ω).rank ≤ 4 * c G) :
    (∀ o, H.Independent ψ ω o →
      let Θ := H.Θ ψ ω o
      H.IsTheta ψ ω o Θ ∧ (∀ M, H.IsTheta ψ ω o M → M = Θ) ∧ Θ.det = 1 ∧
        ∃ Υ : Matrix R (Fin 2) H.𝔽,
          atObject (H.Q ψ ω) o = atObject H.P o * Θ + H.Y ψ ω * Υ) ∧
    ∀ (K : Type) [Field K] [Algebra ℂ K] [Algebra H.𝔽 K] [IsScalarTower ℂ H.𝔽 K]
        (d : H.Variation ψ K),
      let P := overField K H.P
      let Q := overField K (H.Q ψ ω)
      let project := bar (overField K (H.Y ψ ω))
      let dΘ := fun o ↦ (overField K (H.Θ ψ ω o)).map d.D
      (∀ o, H.Independent ψ ω o → ∀ i,
        project ((atObject P o * dΘ o).col i) ∈ H.plane ψ ω K o ⊓
          Submodule.span K {project (P *ᵥ d.a₁), project (P *ᵥ d.a₂),
                            project (Q *ᵥ d.a₁'), project (Q *ᵥ d.a₂')}) ∧
      (∀ 𝓘, H.Joint ψ ω 𝓘 → {o ∈ 𝓘 | dΘ o ≠ 0}.ncard ≤ 4) := by
  have basis (o : Object E R) (ind : H.Independent ψ ω o) :
      ∃ M, H.IsTheta ψ ω o M ∧ M.det = 1 := by
    let x := (o,false)
    let y := (o,true)
    let a : H.Link := ⟨(x,y),Or.inl ⟨rfl,rfl⟩⟩
    have lab : H.linkLabel a = 0 := by
      apply ite_eq_right
      exact fun h ↦ (characterSumsOfPfaffians_aux_end H x).1 h.1
    have e := (variationIdentity H q hq hG ρ hρ ψ hψ ω hY).2 a
    simp only [lab,AddChar.map_zero_eq_one,map_one,one_smul] at e
    have w := (wedgesModuloImage H q hq hG ρ hρ ψ hψ ω hY H.𝔽).2.2.1
    simp only [overField,Algebra.algebraMap_self] at w
    let pr := bar (H.Y ψ ω)
    have pair (A : Matrix R (Node E R) H.𝔽) :
        (fun i ↦ pr ((atObject A o).col i)) = ![pr (A.col x),pr (A.col y)] := by
      funext i
      fin_cases i <;> rfl
    change LinearIndependent H.𝔽 (fun i ↦ pr ((atObject H.P o).col i)) at ind
    rw [pair] at ind
    obtain ⟨M,det,eq⟩ := w _ _ _ _ e ind
    refine ⟨M,fun i ↦ ?_,det⟩
    apply (Submodule.Quotient.mk_eq_zero _).mp
    change pr ((atObject (H.Q ψ ω) o).col i - (atObject H.P o * M).col i) = 0
    rw [map_sub,sub_eq_zero,matrixOfObject_aux_mul]
    have hp := pair H.P
    have hq' := pair (H.Q ψ ω)
    refine (congrFun hq' i).trans ((eq i).trans ?_)
    exact Finset.sum_congr rfl fun j _ ↦ congrArg (M j i • ·) (congrFun hp j).symm
  have theta (o) (ind : H.Independent ψ ω o) : H.IsTheta ψ ω o (H.Θ ψ ω o) := by
    obtain ⟨M,hm,_⟩ := basis o ind
    have h : ∃ N, H.IsTheta ψ ω o N := ⟨M,hm⟩
    rw [Θ,dite_eq_left h]
    exact h.choose_spec
  constructor
  · intro o ind T
    have ht : H.IsTheta ψ ω o T := theta o ind
    have uniq (N) (hn : H.IsTheta ψ ω o N) : N = T :=
      matrixOfObject_aux_unique (H.Y ψ ω) (atObject H.P o) (atObject (H.Q ψ ω) o) ind _ _ hn ht
    obtain ⟨M,hm,det⟩ := basis o ind
    exact ⟨ht,uniq,by rw [← uniq M hm,det],matrixOfObject_aux_lift _ _ _ _ ht⟩
  intro K _ _ _ _ d P Q pr D
  let gens : Set ((R → K) ⧸ LinearMap.range (overField K (H.Y ψ ω)).mulVecLin) := {pr (P *ᵥ d.a₁), pr (P *ᵥ d.a₂), pr (Q *ᵥ d.a₁'), pr (Q *ᵥ d.a₂')}
  let S := Submodule.span K gens
  have mem (o) (ho : H.Independent ψ ω o) (i) : pr ((atObject P o * D o).col i) ∈ S := by
    obtain ⟨U,hU⟩ := matrixOfObject_aux_lift (H.Y ψ ω) (atObject H.P o) (atObject (H.Q ψ ω) o)
      (H.Θ ψ ω o) (theta o ho)
    exact matrixOfObject_aux_der H ψ ω d o _ U hU i
  constructor
  · intro o ho i
    refine ⟨?_,mem o ho i⟩
    rw [matrixOfObject_aux_mul]
    exact Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨j,rfl⟩)
  intro A hA
  let v := fun p : A × Fin 2 ↦ pr ((atObject P p.1.val).col p.2)
  have li : LinearIndependent K v := by
    have base := ((wedgesModuloImage H q hq hG ρ hρ ψ hψ ω hY K).2.2.2 _
      (fun p : A × Bool ↦ H.P.col (p.1.val,p.2))).mp hA.2
    let f : A × Fin 2 → A × Bool := fun p ↦ (p.1,![false,true] p.2)
    have inj : Function.Injective f := by
      rintro ⟨a,i⟩ ⟨b,j⟩ h
      fin_cases i <;> fin_cases j <;> simp [f] at h ⊢ <;> assumption
    have ident : v = (fun p : A × Bool ↦ bar (overField K (H.Y ψ ω))
        (algebraMap H.𝔽 K ∘ H.P.col (p.1.val,p.2))) ∘ f := by
      funext ⟨a,i⟩
      fin_cases i <;> rfl
    rw [ident]
    exact base.comp f inj
  have size : finrank K S ≤ 4 := by
    apply (finrank_span_le_ncard gens (by unfold gens; simp)).trans
    unfold gens
    apply (Set.ncard_insert_le _ _).trans
    apply Nat.add_le_add_right _ 1
    apply (Set.ncard_insert_le _ _).trans
    apply Nat.add_le_add_right _ 1
    apply (Set.ncard_insert_le _ _).trans
    simp
  have count := matrixOfObject_aux_count v li (fun o ↦ D o.val) S (by
    intro o i
    have h := mem o.val (hA.1 _ o.property) i
    rw [matrixOfObject_aux_mul] at h
    exact h)
  have result := count.trans size
  have eq : {o ∈ A | D o ≠ 0} = Subtype.val '' {o : A | D o.val ≠ 0} := by
    ext o
    simp [and_comm]
  rw [eq]
  exact (Set.ncard_image_le (Set.toFinite _)).trans result

end GroupOptimization.DeltaModularIP.Cut
end
