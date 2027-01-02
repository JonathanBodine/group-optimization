import GroupOptimization.DeltaModularIP.CutTheoremForSignedGraphs.MatrixOfObject
import GroupOptimization.DeltaModularIP.CutTheoremForSignedGraphs.UnbalancedClosedWalksHelpers
import GroupOptimization.DeltaModularIP.CutTheoremForSignedGraphs.VariationWedges
import GroupOptimization.DeltaModularIP.CutTheoremForSignedGraphs.WhereMatrixVariesHelpers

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

variable [Field K] [Infinite K] [Fintype I] {U : Type} [AddCommGroup U] [Module K U]

private theorem whereMatrixVaries_aux_avoid (g : I → U → K)
    (lin : ∀ i x y (t : K), g i (x + t • y) = g i x + t * g i y)
    (nz : ∀ i, ∃ x, g i x ≠ 0) : ∃ x, ∀ i, g i x ≠ 0 := by
  suffices ∀ S : Finset I, ∃ x, ∀ i ∈ S, g i x ≠ 0 by
    simpa using this Finset.univ
  intro S
  induction S using Finset.induction_on with
  | empty => exact ⟨0,by simp⟩
  | @insert i S _ ih =>
    obtain ⟨x,hx⟩ := nz i
    obtain ⟨y,hy⟩ := ih
    obtain ⟨t,ht⟩ := Infinite.exists_notMem_finset
      ((insert i S).image fun j ↦ -(g j x) / g j y)
    refine ⟨x + t • y,fun j hj ↦ ?_⟩
    rw [lin]
    by_cases h : g j y = 0
    · have e := (Finset.mem_insert.mp hj).resolve_right fun m ↦ hy j m h
      subst j
      simpa [h] using hx
    intro e
    apply ht
    exact Finset.mem_image.mpr ⟨j,hj,(div_eq_iff h).mpr (neg_eq_of_add_eq_zero_left
      ((add_comm _ _).trans e))⟩

private theorem whereMatrixVaries_aux_both (g : I → U → U → K)
    (left : ∀ i x y (t : K) z, g i (x + t • y) z = g i x z + t * g i y z)
    (right : ∀ i z x y (t : K), g i z (x + t • y) = g i z x + t * g i z y)
    (nz : ∀ i, ∃ x y, g i x y ≠ 0) : ∃ x y, ∀ i, g i x y ≠ 0 := by
  choose x y h using nz
  obtain ⟨a,ha⟩ := whereMatrixVaries_aux_avoid (fun i u ↦ g i u (y i))
    (fun i u v t ↦ left i u v t _) (fun i ↦ ⟨x i,h i⟩)
  obtain ⟨b,hb⟩ := whereMatrixVaries_aux_avoid (fun i ↦ g i a)
    (fun i ↦ right i a) (fun i ↦ ⟨y i,ha i⟩)
  exact ⟨a,b,hb⟩

end

section

variable [AddCommGroup G] (H : PortGraph V E R G) (v : V)

omit [AddCommGroup G] in
private def whereMatrixVaries_aux_mask (s : ℤˣ) (a : Node E R → Functions H.Link ℂ)
    (x : Node E R) :=
  if IsEnd x ∧ H.vertex x = v ∧ H.sign x = s then a x else 0

omit [AddCommGroup G] in
private theorem whereMatrixVaries_aux_linear (s : ℤˣ) (a b : Node E R → Functions H.Link ℂ)
    (t : Functions H.Link ℂ) :
    whereMatrixVaries_aux_mask H v s (a + t • b) =
      whereMatrixVaries_aux_mask H v s a + t • whereMatrixVaries_aux_mask H v s b := by
  ext x
  simp only [whereMatrixVaries_aux_mask,Pi.add_apply,Pi.smul_apply]
  split <;> simp

omit [AddCommGroup G] in
private theorem whereMatrixVaries_aux_single {x y : Node E R} (t : H.Transition x y)
    (e : H.vertex x = v) :
    whereMatrixVaries_aux_mask H v 1 (Pi.single x 1) = Pi.single x 1 ∧
    whereMatrixVaries_aux_mask H v (-1) (Pi.single y 1) = Pi.single y 1 := by
  have h : H.sign y = -1 := by rw [← t.2,t.1.2.2.2,neg_neg]
  constructor
  · ext i
    by_cases hi : i = x
    · subst i
      simp [whereMatrixVaries_aux_mask,t.1.1,e,t.2]
    simp [whereMatrixVaries_aux_mask,hi]
  · ext i
    by_cases hi : i = y
    · subst i
      simp [whereMatrixVaries_aux_mask,t.1.2.1,← t.1.2.2.1,e,h]
    simp [whereMatrixVaries_aux_mask,hi]

variable [Fintype E] [Fintype R]

private def whereMatrixVaries_aux_sum (w : H.Link → H.𝔽) : Derivation ℂ H.𝔽 H.𝔽 :=
  ∑ l, w l • (rationalFunctions_aux_diff (K := ℂ) l).choose

omit [AddCommGroup G] in
private theorem whereMatrixVaries_aux_eval (w : H.Link → H.𝔽) (f : H.𝔽) :
    whereMatrixVaries_aux_sum H w f = ∑ l, w l * diff l f := by
  let ev : Derivation ℂ H.𝔽 H.𝔽 →+ H.𝔽 :=
    { toFun := fun d ↦ d f, map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
  unfold whereMatrixVaries_aux_sum
  change ev (∑ l, w l • (rationalFunctions_aux_diff (K := ℂ) l).choose) = _
  rw [map_sum]
  exact Finset.sum_congr rfl fun l _ ↦
    congrArg (w l * ·) ((rationalFunctions_aux_diff (K := ℂ) l).choose_spec.1 f)

omit [AddCommGroup G] in
private theorem whereMatrixVaries_aux_z (w : H.Link → H.𝔽) (a : H.Link) :
    whereMatrixVaries_aux_sum H w (z ℂ a) = w a := by
  rw [whereMatrixVaries_aux_eval]
  have e (i : H.Link) : diff i (z ℂ a) = if i = a then 1 else 0 := by
    obtain ⟨d,h,g⟩ := rationalFunctions_aux_diff (K := ℂ) i
    rw [← h,g]
    split_ifs <;> rfl
  simp [e]

private def whereMatrixVaries_aux_w (a b : Node E R → H.𝔽) (l : H.Link) :=
  whereMatrixVaries_aux_mask H v 1 a l.val.1 * whereMatrixVaries_aux_mask H v (-1) b l.val.2

private theorem whereMatrixVaries_aux_d (a b : Node E R → H.𝔽) (χ : AddChar G ℂ) :
    let D := whereMatrixVaries_aux_sum H (whereMatrixVaries_aux_w H v a b)
    let u := fun s p x ↦ algebraMap ℂ H.𝔽 (χ (H.nodeLabel x)) *
      whereMatrixVaries_aux_mask H v s p x
    (H.T χ).map D = wedge (u 1 a) (u (-1) b) := by
  intro D u
  have tr (x y) (h : ¬ H.Transition x y) : u 1 a x * u (-1) b y = 0 := by
    unfold u whereMatrixVaries_aux_mask
    split
    · rename_i hx
      split
      · rename_i hy
        exact (h ⟨⟨hx.1,hy.1,hx.2.1.trans hy.2.1.symm,by rw [hx.2.2,hy.2.2,neg_neg]⟩,hx.2.2⟩).elim
      simp
    simp
  have ent (l : H.Link) : D (algebraMap ℂ H.𝔽 (χ (H.linkLabel l)) * z ℂ l) =
      u 1 a l.val.1 * u (-1) b l.val.2 := by
    rw [Derivation.leibniz,Derivation.map_algebraMap,smul_zero,add_zero,smul_eq_mul,
      show D (z ℂ l) = _ from whereMatrixVaries_aux_z H _ l]
    by_cases ht : H.Transition l.val.1 l.val.2
    · simp only [linkLabel,ht,ite_true,AddChar.map_add_eq_mul,map_mul,u,whereMatrixVaries_aux_w]
      ring
    rw [tr _ _ ht]
    unfold whereMatrixVaries_aux_w whereMatrixVaries_aux_mask
    split
    · rename_i hx
      split
      · rename_i hy
        exact (ht ⟨⟨hx.1,hy.1,hx.2.1.trans hy.2.1.symm,by rw [hx.2.2,hy.2.2,neg_neg]⟩,hx.2.2⟩).elim
      simp
    simp
  ext x y
  simp only [Matrix.map_apply,T,Matrix.of_apply,wedge,Matrix.sub_apply,Matrix.vecMulVec_apply]
  rw [mul_comm (u (-1) b x)]
  split
  · rename_i l
    rw [ent ⟨(x,y),l⟩,tr y x (fun g ↦ characterSumsOfPfaffians_aux_asymm H x y l (.inr g)),sub_zero]
  · rename_i nx
    rw [tr x y (fun g ↦ nx (.inr g)),zero_sub]
    split
    · rename_i l
      rw [map_neg,ent ⟨(y,x),l⟩]
    · rename_i ny
      rw [tr y x (fun g ↦ ny (.inr g)),map_zero,neg_zero]

private def whereMatrixVaries_aux_var (ψ : AddChar G ℂ) (a b : Node E R → H.𝔽) :
    H.Variation ψ H.𝔽 where
  D := whereMatrixVaries_aux_sum H (whereMatrixVaries_aux_w H v a b)
  a₁ := whereMatrixVaries_aux_mask H v 1 a
  a₂ := whereMatrixVaries_aux_mask H v (-1) b
  a₁' := fun x ↦ algebraMap ℂ H.𝔽 (ψ (H.nodeLabel x)) * whereMatrixVaries_aux_mask H v 1 a x
  a₂' := fun x ↦ algebraMap ℂ H.𝔽 (ψ (H.nodeLabel x)) * whereMatrixVaries_aux_mask H v (-1) b x
  trivial := by
    simpa [overField,Algebra.algebraMap_self] using whereMatrixVaries_aux_d H v a b 1
  twisted := by
    simpa [overField,Algebra.algebraMap_self] using whereMatrixVaries_aux_d H v a b ψ

private def whereMatrixVaries_aux_test (f : H.𝔽) (a b : Node E R → H.𝔽) :=
  whereMatrixVaries_aux_sum H (whereMatrixVaries_aux_w H v a b) f

omit [AddCommGroup G] in
private theorem whereMatrixVaries_aux_L (f : H.𝔽) (x y : Node E R → H.𝔽)
    (t : H.𝔽) (z : Node E R → H.𝔽) :
    whereMatrixVaries_aux_test H v f (x + t • y) z =
      whereMatrixVaries_aux_test H v f x z + t * whereMatrixVaries_aux_test H v f y z := by
  simp only [whereMatrixVaries_aux_test,whereMatrixVaries_aux_eval,whereMatrixVaries_aux_w,
    whereMatrixVaries_aux_linear,Pi.add_apply,Pi.smul_apply,smul_eq_mul,Finset.mul_sum,
    ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intros
  ring

omit [AddCommGroup G] in
private theorem whereMatrixVaries_aux_R (f : H.𝔽) (z x y : Node E R → H.𝔽)
    (t : H.𝔽) :
    whereMatrixVaries_aux_test H v f z (x + t • y) =
      whereMatrixVaries_aux_test H v f z x + t * whereMatrixVaries_aux_test H v f z y := by
  simp only [whereMatrixVaries_aux_test,whereMatrixVaries_aux_eval,whereMatrixVaries_aux_w,
    whereMatrixVaries_aux_linear,Pi.add_apply,Pi.smul_apply,smul_eq_mul,Finset.mul_sum,
    ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intros
  ring

private theorem whereMatrixVaries_aux_live (ψ : AddChar G ℂ) (ω : ℂˣ)
    (o : Object E R) (h : v ∈ H.X ψ ω o) :
    ∃ i j, ∃ a b, whereMatrixVaries_aux_test H v (H.Θ ψ ω o i j) a b ≠ 0 := by
  obtain ⟨l,t,hv,i,j,hf⟩ := h
  obtain ⟨hp,hn⟩ := whereMatrixVaries_aux_single H v t hv
  refine ⟨i,j,Pi.single l.val.1 1,Pi.single l.val.2 1,?_⟩
  rw [whereMatrixVaries_aux_test,whereMatrixVaries_aux_eval,Finset.sum_eq_single l]
  · simpa [whereMatrixVaries_aux_w,hp,hn] using (show diff l _ ≠ 0 from hf)
  · intro k _ hk
    have ne : k.val.1 ≠ l.val.1 ∨ k.val.2 ≠ l.val.2 :=
      not_and_or.mp (fun e ↦ hk (Subtype.ext (Prod.ext e.1 e.2)))
    rcases ne with e|e <;> simp [whereMatrixVaries_aux_w,hp,hn,e]
  · simp

end

private theorem whereMatrixVaries_aux_block [Field K] [Fintype I]
    (Y : Matrix I I K) (P : Matrix I (Fin 2) K) (D : Matrix (Fin 2) (Fin 2) K)
    (ind : LinearIndependent K (fun i ↦ bar Y (P.col i)))
    (x y a b : I → K)
    (free : Equality.Independent (Equality.space Y ⊔ LinearMap.range P.mulVecLin) x y)
    (coords : LinearIndependent K ![bar Y x,bar Y y] →
      ∃ B : Matrix (Fin 2) (Fin 2) K, B.det = 1 ∧ ∀ i : Fin 2,
        ![bar Y a,bar Y b] i = ∑ j, B j i • ![bar Y x,bar Y y] j)
    (mem : ∀ i, bar Y ((P * D).col i) ∈
      Submodule.span K {bar Y x,bar Y y,bar Y a,bar Y b}) : D = 0 := by
  have li : LinearIndependent K ![bar Y x,bar Y y] := by
    apply LinearIndependent.pair_iff.mpr
    intro r s h
    rw [← map_smul,← map_smul,← map_add] at h
    exact free r s (Submodule.mem_sup_left ((Submodule.Quotient.mk_eq_zero _).mp h))
  obtain ⟨B,_,hb⟩ := coords li
  let L := Submodule.span K {bar Y x,bar Y y}
  have ha (i : Fin 2) : ![bar Y a,bar Y b] i ∈ L := by
    rw [hb]
    apply L.sum_mem
    intro j _
    apply L.smul_mem
    apply Submodule.subset_span
    fin_cases j <;> simp
  have sub : Submodule.span K {bar Y x,bar Y y,bar Y a,bar Y b} ≤ L := by
    apply Submodule.span_le.mpr
    simp only [Set.insert_subset_iff,Set.singleton_subset_iff,SetLike.mem_coe]
    exact ⟨Submodule.subset_span (by simp),Submodule.subset_span (by simp),ha 0,ha 1⟩
  ext i j
  obtain ⟨r,s,e⟩ := Submodule.mem_span_pair.mp (sub (mem j))
  have he : r • x + s • y - (P * D).col j ∈ Equality.space Y := by
    apply (Submodule.Quotient.mk_eq_zero _).mp
    change bar Y _ = 0
    rw [map_sub,map_add,map_smul,map_smul,e,sub_self]
  have hm : (P * D).col j ∈ LinearMap.range P.mulVecLin := ⟨D.col j,rfl⟩
  obtain ⟨rfl,rfl⟩ := free r s (Submodule.mem_sup.mpr ⟨_,he,_,hm,sub_add_cancel _ _⟩)
  rw [zero_smul,zero_smul,zero_add,matrixOfObject_aux_mul] at e
  exact Fintype.linearIndependent_iff.mp ind (fun i ↦ D i j) e.symm i

private theorem whereMatrixVaries_aux_find [AddCommGroup G] [Fintype E] [Fintype R]
    (H : PortGraph V E R G) (v : V) (ψ : AddChar G ℂ) (ω : ℂˣ)
    (o : Object E R) (h : v ∈ H.X ψ ω o)
    (x y : Node E R) (t : H.Transition x y) (e : H.vertex x = v)
    (free : Equality.Independent (H.Ξ ψ ω o) (H.P.col x) (H.P.col y)) :
    ∃ d : H.Variation ψ H.𝔽, (H.Θ ψ ω o).map d.D ≠ 0 ∧
      Equality.Independent (H.Ξ ψ ω o) (H.P *ᵥ d.a₁) (H.P *ᵥ d.a₂) := by
  obtain ⟨u,hu,xu,yu⟩ := free.dual
  obtain ⟨w,hw,yw,xw⟩ := free.swap.dual
  obtain ⟨i,j,hij⟩ := whereMatrixVaries_aux_live H v ψ ω o h
  let F := whereMatrixVaries_aux_test H v (H.Θ ψ ω o i j)
  let A := fun a ↦ H.P *ᵥ whereMatrixVaries_aux_mask H v 1 a
  let B := fun b ↦ H.P *ᵥ whereMatrixVaries_aux_mask H v (-1) b
  let C := fun a b ↦ (A a ⬝ᵥ u) * (B b ⬝ᵥ w) - (B b ⬝ᵥ u) * (A a ⬝ᵥ w)
  let g := fun k : Bool ↦ if k then F else C
  have l (k : Bool) (a b : Node E R → H.𝔽) (r : H.𝔽) (c) :
      g k (a + r • b) c = g k a c + r * g k b c := by
    cases k
    · simp only [g,ite_false,Bool.false_eq_true,C,A,whereMatrixVaries_aux_linear,
        Matrix.mulVec_add,Matrix.mulVec_smul,add_dotProduct,smul_dotProduct,smul_eq_mul]
      ring
    exact whereMatrixVaries_aux_L _ _ _ _ _ _ _
  have r (k : Bool) (c a b : Node E R → H.𝔽) (r : H.𝔽) :
      g k c (a + r • b) = g k c a + r * g k c b := by
    cases k
    · simp only [g,ite_false,Bool.false_eq_true,C,B,whereMatrixVaries_aux_linear,
        Matrix.mulVec_add,Matrix.mulVec_smul,add_dotProduct,smul_dotProduct,smul_eq_mul]
      ring
    exact whereMatrixVaries_aux_R _ _ _ _ _ _ _
  have nz (k : Bool) : ∃ a b, g k a b ≠ 0 := by
    cases k
    · obtain ⟨p,n⟩ := whereMatrixVaries_aux_single H v t e
      refine ⟨Pi.single x 1,Pi.single y 1,?_⟩
      change C _ _ ≠ 0
      simp only [C,A,B,p,n,Matrix.mulVec_single_one,yu,zero_mul,sub_zero]
      exact mul_ne_zero xu yw
    exact hij
  obtain ⟨a,b,hg⟩ := whereMatrixVaries_aux_both g l r nz
  refine ⟨whereMatrixVaries_aux_var H v ψ a b,fun he ↦ hg true ?_,
    whereMatrixVaries_aux_ind _ u w _ _ hu hw (hg false)⟩
  exact congrArg (fun M ↦ M i j) he

private theorem whereMatrixVaries_aux_gauge [Field K] [Algebra ℂ K]
    [Fintype I] (Y : Matrix I I K) (P Q : Matrix I (Fin 2) K)
    (T U : Matrix (Fin 2) (Fin 2) K) (L : Matrix I (Fin 2) K) (D : Matrix I I K)
    (d : Derivation ℂ K K) (ind : LinearIndependent K (fun i ↦ bar Y (P.col i)))
    (e : Q = P * T + Y * L) (hp : P.map d = -(D * P + P * U))
    (hq : Q.map d = -(D * Q + Q * U)) (hy : Y.map d = -(D * Y + Y * D))
    (ht : T.map d = 0) : U * T = T * U := by
  have h := congrArg (fun M ↦ Matrix.map M d) e
  rw [hq,Matrix.map_add _ (map_add _),Equality.derive_mul,Equality.derive_mul,hp,hy,ht,e] at h
  have eq : P * (U * T - T * U) = Y * (L * U - D * L + L.map d) := by
    simp only [Matrix.mul_add,Matrix.add_mul,Matrix.neg_mul,Matrix.mul_zero,Matrix.mul_sub,
      Matrix.mul_assoc] at h ⊢
    linear_combination (norm := abel) h
  ext i j
  apply sub_eq_zero.mp
  apply Fintype.linearIndependent_iff.mp ind ((U * T - T * U).col j) _ i
  change ∑ k, (U * T - T * U) k j • bar Y (P.col k) = 0
  rw [← matrixOfObject_aux_mul,eq]
  exact (Submodule.Quotient.mk_eq_zero _).mpr ⟨(L * U - D * L + L.map d).col j,rfl⟩

private theorem whereMatrixVaries_aux_gaugeInv [Fintype V] [Fintype E] [Fintype R]
    [AddCommGroup G] [Fintype G] (H : PortGraph V E R G) (c : Node E R → H.𝔽)
    (w : H.Link → H.𝔽) (hw : ∀ a : H.Link, w a = (c a.val.1 + c a.val.2) * z ℂ a)
    (χ : AddChar G ℂ) (x y : Node E R) :
    whereMatrixVaries_aux_sum H w ((H.T χ)⁻¹ x y) = -(c x + c y) * (H.T χ)⁻¹ x y := by
  let D := Matrix.diagonal c
  let A := H.T χ
  let d := whereMatrixVaries_aux_sum H w
  have eq : A.map d = D * A + A * D := by
    ext i j
    simp only [Matrix.map_apply,Matrix.add_apply,D,Matrix.diagonal_mul,Matrix.mul_diagonal,A,
      T,Matrix.of_apply]
    split_ifs <;> simp only [d,map_neg,Derivation.leibniz,Derivation.map_algebraMap,smul_eq_mul,
      whereMatrixVaries_aux_z,hw,map_zero] <;> ring
  have unit := (characterSumsOfPfaffians_aux_inverse H χ).1
  have e := Equality.derive_inv d A unit
  rw [eq,Matrix.mul_add,Matrix.add_mul,← Matrix.mul_assoc A⁻¹ A,A.nonsing_inv_mul unit,
    Matrix.one_mul,Matrix.mul_assoc A⁻¹ (D * A),Matrix.mul_assoc D A,A.mul_nonsing_inv unit,
    Matrix.mul_one] at e
  have h := congrArg (fun M ↦ M x y) e
  change d (A⁻¹ x y) = -(c x + c y) * A⁻¹ x y
  simp only [Matrix.map_apply,Matrix.neg_apply,Matrix.add_apply,D,Matrix.diagonal_mul,
    Matrix.mul_diagonal] at h
  rw [h]
  ring

private theorem whereMatrixVaries_aux_diagonal [Fintype V] [Fintype E] [Fintype R]
    [AddCommGroup G] [Fintype G] (H : PortGraph V E R G) (ψ : AddChar G ℂ) (ω : ℂˣ)
    (o : Object E R) (ind : H.Independent ψ ω o)
    (rep : ∃ L : Matrix R (Fin 2) H.𝔽, atObject (H.Q ψ ω) o = atObject H.P o * H.Θ ψ ω o + H.Y ψ ω * L)
    (no : ¬ H.UnbalancedIn (H.X ψ ω o)) : (H.Θ ψ ω o).IsDiag := by
  obtain ⟨s,c,flip,atEnd⟩ := unbalancedClosedWalks_aux_colors H (H.X ψ ω o) no
  let u := fun x ↦ ((c x : ℤ) : H.𝔽)
  let k : Fin 2 → Node E R := ![(o,false),(o,true)]
  let L := Matrix.diagonal (fun i ↦ u (leaf i))
  let U := Matrix.diagonal (u ∘ k)
  let w := fun a : H.Link ↦ (u a.val.1 + u a.val.2) * z ℂ a
  let d := whereMatrixVaries_aux_sum H w
  have fixed : (H.Θ ψ ω o).map d = 0 := by
    ext i j
    simp only [Matrix.map_apply,Matrix.zero_apply,d,whereMatrixVaries_aux_eval]
    apply Finset.sum_eq_zero
    intro l _
    by_cases h : Involves (H.Θ ψ ω o i j) l
    · suffices c l.val.2 = -c l.val.1 by simp [w,u,this]
      rcases l.property with p|t
      · rw [p.2,flip]
      have hv : H.vertex l.val.1 ∈ H.X ψ ω o := ⟨l,t,rfl,i,j,h⟩
      rw [atEnd _ t.1.1 hv,atEnd _ t.1.2.1 (t.1.2.2.1 ▸ hv),t.1.2.2.1,t.1.2.2.2,
        neg_mul,neg_neg]
    rw [not_not.mp h,mul_zero]
  have val := whereMatrixVaries_aux_gaugeInv H u w (fun _ ↦ rfl)
  obtain ⟨M,hm⟩ := rep
  have eq : U * H.Θ ψ ω o = H.Θ ψ ω o * U := by
    apply whereMatrixVaries_aux_gauge (H.Y ψ ω) (atObject H.P o) (atObject (H.Q ψ ω) o)
      _ _ M L d ind hm _ _ _ fixed
    · ext i j
      simp only [atObject,P,Matrix.map_apply,Matrix.submatrix_apply,d,val,Matrix.neg_apply,
        Matrix.add_apply,L,U,k,Matrix.diagonal_mul,Matrix.mul_diagonal,Function.comp_apply,id_eq]
      ring
    · ext i j
      simp only [atObject,Q,S,Matrix.map_apply,Matrix.submatrix_apply,Matrix.diagonal_mul,
        Matrix.neg_apply,Matrix.add_apply,L,U,k,Matrix.mul_diagonal,Function.comp_apply,id_eq,
        d,Derivation.leibniz,smul_eq_mul,Derivation.map_algebraMap,val]
      ring
    · ext i j
      simp only [Y,Ψ,S,Matrix.map_apply,Matrix.sub_apply,Matrix.submatrix_apply,Matrix.mul_diagonal,
        Matrix.diagonal_mul,Matrix.neg_apply,Matrix.add_apply,L,d,map_sub,Derivation.leibniz,
        smul_eq_mul,Derivation.map_algebraMap,val]
      ring
  have ne : u (o,false) ≠ u (o,true) := by
    have f : c (o,true) = -c (o,false) := flip (o,false)
    simp only [u,f,Units.val_neg,Int.cast_neg]
    have h : ((c (o,false) : ℤ) : H.𝔽) ≠ 0 := by exact_mod_cast (c (o,false)).ne_zero
    exact fun e ↦ h (by linear_combination (norm := ring) e / 2)
  intro i j h
  have neq : u (k i) ≠ u (k j) := by
    fin_cases i <;> fin_cases j <;> first | exact ne | exact ne.symm | exact (h rfl).elim
  have e := congrArg (fun A ↦ A i j) eq
  simp only [U,Matrix.diagonal_mul,Matrix.mul_diagonal,Function.comp_apply] at e
  exact (mul_eq_zero.mp (show (u (k i) - u (k j)) * H.Θ ψ ω o i j = 0 by
    rw [sub_mul,e,mul_comm,sub_self])).resolve_left (sub_ne_zero.mpr neq)

/-- Lemma I.21 (Where the matrix of an object varies). In H♮ of Lemma I.17,
at most four sets Xₒ of a jointly independent family contain a given vertex.
At such a vertex every transition is dependent modulo Ξₒ. For a mixed
object the graph on Xₒ contains an unbalanced cycle. -/
theorem whereMatrixVaries [Fintype V] [Fintype E] [Fintype R] [AddCommGroup G] [Fintype G]
    (H : PortGraph V E R G) (q : ℕ) (hq : H.PackingAtMost q) (hG : 2 ≤ Fintype.card G)
    (ρ : G) (hρ : H.Missing ρ) (ψ : AddChar G ℂ) (hψ : ψ ≠ 1)
    (ω : ℂˣ) (hY : (H.Y ψ ω).rank ≤ 4 * c G)
    (stable : ∀ O : Set (Object E R), O.ncard ≤ b₀ G q →
      (H.YAfter ψ ω O).rank = (H.Y ψ ω).rank) :
    (∀ 𝓘, H.Joint ψ ω 𝓘 → ∀ v, {o ∈ 𝓘 | v ∈ H.X ψ ω o}.ncard ≤ 4) ∧
    (∀ o, H.Independent ψ ω o → ∀ v ∈ H.X ψ ω o, ∀ x y, H.Transition x y →
      H.vertex x = v → H.Bad (H.Ξ ψ ω o) x y) ∧
    (∀ o, H.Mixed ψ ω o → H.UnbalancedIn (H.X ψ ω o)) := by
  have th := matrixOfObject H q hq hG ρ hρ ψ hψ ω hY
  refine ⟨?_,?_,?_⟩
  · intro A joint v
    let J := {o ∈ A | v ∈ H.X ψ ω o}
    choose i j live using fun o : J ↦ whereMatrixVaries_aux_live H v ψ ω o.val o.property.2
    let f := fun o : J ↦ H.Θ ψ ω o.val (i o) (j o)
    obtain ⟨a,b,h⟩ := whereMatrixVaries_aux_both (fun o ↦ whereMatrixVaries_aux_test H v (f o))
      (fun o ↦ whereMatrixVaries_aux_L H v (f o)) (fun o ↦ whereMatrixVaries_aux_R H v (f o)) live
    let d := whereMatrixVaries_aux_var H v ψ a b
    have bound := (th.2 H.𝔽 d).2 A joint
    simp only [overField,Algebra.algebraMap_self] at bound
    refine le_trans (Set.ncard_le_ncard ?_) bound
    intro o ho
    exact ⟨ho.1,fun e ↦ h ⟨o,ho⟩ (congrArg (fun M ↦ M (i ⟨o,ho⟩) (j ⟨o,ho⟩)) e)⟩
  · intro o ind v hv x y t e free
    obtain ⟨d,nz,li⟩ := whereMatrixVaries_aux_find H v ψ ω o hv x y t e
      (wedgesModuloImage_aux_ind _ _ _ free)
    have hw := variationWedges H q hq hG ρ hρ ψ hψ ω hY H.𝔽 d
    have coord := (wedgesModuloImage H q hq hG ρ hρ ψ hψ ω hY H.𝔽).2.2.1
    have hm := (th.2 H.𝔽 d).1 o ind
    simp only [overField,Algebra.algebraMap_self] at hw coord hm
    exact nz (whereMatrixVaries_aux_block (H.Y ψ ω) (atObject H.P o) _ ind _ _ _ _ li
      (coord _ _ _ _ hw) (fun i ↦ (hm i).2))
  · intro o m
    by_contra no
    exact m.2 (whereMatrixVaries_aux_diagonal H ψ ω o m.1 (th.1 o m.1).2.2.2 no)

end GroupOptimization.DeltaModularIP.Cut
end
