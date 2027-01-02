import GroupOptimization.DeltaModularIP.CutTheoremForSignedGraphs.CuttingDependentLinks
import GroupOptimization.DeltaModularIP.CutTheoremForSignedGraphs.WalkExpansion
import GroupOptimization.DeltaModularIP.CutTheoremForSignedGraphs.WhereMatrixVaries
import GroupOptimization.DeltaModularIP.Shared.Flow.Restrict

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

variable [Fintype V] [Fintype E] [Fintype R] [AddCommGroup G] [Fintype G]
    (H : PortGraph V E R G)

private theorem fewMixedObjects_aux_bad (W : Submodule H.𝔽 (R → H.𝔽))
    (x : Node E R) (hx : IsEnd x)
    (h : ∀ y, H.Turn x y → ¬ Equality.Independent W (H.P.col x) (H.P.col y)) :
    H.Bad W (x.1,false) (x.1,true) := by
  intro li
  have pair := wedgesModuloImage_aux_ind _ _ _ li
  have free : Equality.Independent W (H.P.col x) (H.P.col (mate x)) := by
    rcases x with ⟨o,b⟩
    cases b
    · exact pair
    exact pair.swap
  obtain ⟨u,hu,xu,mu⟩ := free.dual
  obtain ⟨v,hv,mv,xv⟩ := free.swap.dual
  have kill (y) (t : H.Turn x y) : H.P.col y ⬝ᵥ v = 0 := by
    by_contra nz
    exact h y t (whereMatrixVaries_aux_ind W u v _ _ hu hv (by
      rw [xv,mul_zero,sub_zero]
      exact mul_ne_zero xu nz))
  have product : H.P * H.T 1 = (1 : Matrix (Node E R) _ H.𝔽).submatrix leaf id := by
    rw [← Matrix.nonsing_inv_mul _ (characterSumsOfPfaffians_aux_inverse H 1).1]
    rfl
  have zero : (H.P * H.T 1).col x = 0 := by
    ext f
    have n : leaf f ≠ x := fun e ↦ hx ⟨f,e⟩
    simp [product,n]
  have z := congrArg (fun w ↦ w ⬝ᵥ v) zero
  change H.P *ᵥ (H.T 1).col x ⬝ᵥ v = (0 : R → H.𝔽) ⬝ᵥ v at z
  rw [zero_dotProduct,dotProduct_comm,Matrix.dotProduct_mulVec,dotProduct,
      Finset.sum_eq_single (mate x)] at z
  · apply mul_ne_zero (show (v ᵥ* H.P) (mate x) ≠ 0 by
      change v ⬝ᵥ H.P.col (mate x) ≠ 0
      rwa [dotProduct_comm]) _ z
    have nz := deletingObjects_aux_base H 1 ∅ (mate x)
    simpa [deletingObjects_aux_B,walkDigraph_aux_mate] using nz
  · intro y _ ne
    by_cases n : H.T 1 y x = 0
    · exact mul_eq_zero_of_right _ n
    have t : H.Turn x y := by
      by_cases t : H.Transition x y
      · exact t.1
      by_cases r : H.Transition y x
      · exact ⟨r.1.2.1,r.1.1,r.1.2.2.1.symm,by rw [r.1.2.2.2,neg_neg]⟩
      have a : x ≠ mate y := fun e ↦ ne (by rw [e,walkDigraph_aux_mate])
      exact (n (by simp [T,IsLink,ne,a,r,t])).elim
    apply mul_eq_zero_of_left
    change v ⬝ᵥ H.P.col y = 0
    rw [dotProduct_comm,kill y t]
  · simp

private theorem fewMixedObjects_aux_splice (O : Set (Object E R)) (x y : Node E R)
    (t : H.Turn x y)
    (ax : differenceOfBoundedRank_aux_reach H Set.univ O (.inl x))
    (ay : differenceOfBoundedRank_aux_reach H Set.univ O (.inl y)) :
    ∃ w, H.Survives O w ∧ Traverses w x.1 := by
  obtain ⟨A,⟨a,_,⟨_,⟨f,_,rfl⟩,ha⟩,_,m,la⟩,sa⟩ := differenceOfBoundedRank_aux_path H _ _ _ ax
  obtain ⟨B,⟨b,_,⟨_,⟨g,_,rfl⟩,hb⟩,_,n,lb⟩,sb⟩ := differenceOfBoundedRank_aux_path H _ _ _ ay
  rw [Set.mem_singleton_iff.mp m] at la
  rw [Set.mem_singleton_iff.mp n] at lb
  let s : WalkVertex V E R := .inr (H.vertex x,-H.sign x)
  let π := A ++ [s] ++ reverseWalk B
  have bh : (reverseWalk B).head? = some (.inl (mate y)) := by simp [reverseWalk,lb,starVertex]
  have bl : (reverseWalk B).getLast? = some (.inl (leaf g)) := by
    simp [reverseWalk,hb,starVertex,walkDigraph_aux_mate]
  have br : H.Walk (reverseWalk B) := (walkDigraph H).2.2.2.2.2.2.1 B b
  have ch : π.IsChain H.Arc := by
    have l : (A ++ [s]).IsChain H.Arc := by
      rw [List.isChain_append]
      refine ⟨a.2,by simp,?_⟩
      simp [la,walkDigraph_aux_out,t.1,s]
    rw [List.isChain_append]
    refine ⟨l,br.2,?_⟩
    simp [bh,walkDigraph_aux_in,walkDigraph_aux_mate,t.2.1,s,t.2.2.1,t.2.2.2]
  have ss : H.SourceSink π := by
    refine ⟨⟨by simp [π],ch⟩,⟨_,⟨f,rfl⟩,?_⟩,_,⟨g,rfl⟩,?_⟩
    · unfold π
      rw [List.head?_append_of_ne_nil _ (by simp),List.head?_append_of_ne_nil _ a.1]
      exact ha
    unfold π
    rw [List.getLast?_append_of_ne_nil _ br.1]
    exact bl
  obtain ⟨w,hw,e⟩ := (walkDigraph H).2.2.2.2.2.2.2.2.1.surjOn ss
  have occ := ((walkDigraph H).2.2.2.2.2.2.2.2.2.1 w hw).1
  rw [e] at occ
  refine ⟨w,⟨hw,?_⟩,(occ _).mpr ⟨x,List.mem_append_left _
    (List.mem_append_left _ (List.mem_of_getLast? la)),rfl⟩⟩
  intro u m
  obtain ⟨z,hz,eq⟩ := (occ u.1).mp ⟨u,m,rfl⟩
  rw [← eq]
  rcases List.mem_append.mp hz with l|r
  · rcases List.mem_append.mp l with h|h
    · exact sa _ h
    simp [s] at h
  obtain ⟨p,hp,h⟩ := List.mem_map.mp r
  cases p with
  | inl k =>
    have e : mate k = z := Sum.inl.inj h
    rw [← e]
    exact sb k (List.mem_reverse.mp hp)
  | inr _ => contradiction

-- Adjoining one column tests membership in the image. When the rank of Y
-- is unchanged, specialization preserves this membership by the minor bound.
private theorem fewMixedObjects_aux_mem {U : Type} [Fintype U] {M : Set I}
    (Y Z : Matrix U U (Functions I ℂ)) (a b : U → Functions I ℂ)
    (h : ∀ i j, rationalFunctions_aux_rel M (Y i j) (Z i j))
    (g : ∀ i, rationalFunctions_aux_rel M (a i) (b i))
    (rank : Y.rank ≤ Z.rank) (m : a ∈ Equality.space Y) : b ∈ Equality.space Z := by
  let aug := fun (A : Matrix U U (Functions I ℂ)) (v : U → Functions I ℂ) ↦
    Matrix.of fun (i : U) (j : Option U) ↦ j.elim (v i) (A i)
  have rel : ∀ i j, rationalFunctions_aux_rel M (aug Y a i j) (aug Z b i j) := by
    rintro i (_|j)
    · exact g i
    exact h i j
  have low : Equality.space (aug Y a) ≤ Equality.space Y := by
    apply Equality.space_le
    rintro (_|j)
    · exact m
    exact Equality.col_mem _ j
  have le : Equality.space Z ≤ Equality.space (aug Z b) :=
    Equality.space_le _ (fun j ↦ Equality.col_mem _ (some j))
  have e : Equality.space Z = Equality.space (aug Z b) :=
    Submodule.eq_of_le_of_finrank_le le ((rankStableGraph_aux_rank _ _ rel).trans
      ((Submodule.finrank_mono low).trans rank))
  rw [e]
  exact Equality.col_mem _ none

variable (ψ : AddChar G ℂ) (ω : ℂˣ) (O : Set (Object E R))

private def fewMixedObjects_aux_P :=
  (deletingObjects_aux_B H 1 O)⁻¹.submatrix leaf id

private def fewMixedObjects_aux_Q :=
  H.S ω * (deletingObjects_aux_B H ψ O)⁻¹.submatrix leaf id

private def fewMixedObjects_aux_Y :=
  (fewMixedObjects_aux_P H O).submatrix id leaf -
    (fewMixedObjects_aux_Q H ψ ω O).submatrix id leaf * H.S ω

private theorem fewMixedObjects_aux_specialize (o : Object E R) (N : Matrix (Fin 2) (Fin 2) H.𝔽)
    (theta : H.IsTheta ψ ω o N)
    (stable : (H.YAfter ψ ω O).rank = (H.Y ψ ω).rank)
    (fixed : ∀ i j, ∀ a ∈ H.incidentTransitions O, ¬Involves (N i j) a) :
    let P := fewMixedObjects_aux_P H O
    let Q := fewMixedObjects_aux_Q H ψ ω O
    let Y := fewMixedObjects_aux_Y H ψ ω O
    ∀ i, (atObject Q o - atObject P o * N).col i ∈ Equality.space Y := by
  intro P Q Y i
  let M := H.incidentTransitions O
  have inv (χ : AddChar G ℂ) (x y : Node E R) :
      rationalFunctions_aux_rel M ((H.T χ)⁻¹ x y) ((deletingObjects_aux_B H χ O)⁻¹ x y) := by
    by_cases keep : x.1 ∉ O ∧ y.1 ∉ O
    · obtain ⟨reg,eq,_⟩ := deletingObjects H O χ
      have r := rationalFunctions_aux_toRel (reg x y)
      have v : ζ (H.incidentTransitions O) ((H.T χ)⁻¹ x y) =
          (deletingObjects_aux_B H χ O)⁻¹ x y :=
        (eq ⟨x,keep.1⟩ ⟨y,keep.2⟩).trans
          (deletingObjects_aux_keep H χ O ⟨x,keep.1⟩ ⟨y,keep.2⟩).symm
      rw [v] at r
      exact r
    -- The rank comparison also retains the isolated baseline blocks.
    exact deletingObjects_aux_inverse (deletingObjects_aux_entries H χ O)
      (deletingObjects_aux_unit H χ O).ne_zero x y
  have rp (x y) : rationalFunctions_aux_rel M (H.P x y) (P x y) := inv 1 _ _
  have rq (x y) : rationalFunctions_aux_rel M (H.Q ψ ω x y) (Q x y) := by
    unfold Q fewMixedObjects_aux_Q PortGraph.Q
    rw [S,Matrix.diagonal_mul,Matrix.diagonal_mul]
    exact rationalFunctions_aux_mul (rationalFunctions_aux_const _ _) (inv ψ _ _)
  have ry (x y) : rationalFunctions_aux_rel M (H.Y ψ ω x y) (Y x y) := by
    unfold Y fewMixedObjects_aux_Y fewMixedObjects_aux_Q
    rw [PortGraph.Y,S,Matrix.sub_apply,Matrix.sub_apply,Matrix.mul_diagonal,
      Matrix.mul_diagonal,Matrix.submatrix_apply _ id,Matrix.submatrix_apply _ id,
      Matrix.diagonal_mul,Matrix.diagonal_mul,sub_eq_add_neg,sub_eq_add_neg]
    exact rationalFunctions_aux_add (rp _ _) (rationalFunctions_aux_neg (rationalFunctions_aux_mul
      (rationalFunctions_aux_mul (rationalFunctions_aux_const _ _) (inv ψ _ _))
      (rationalFunctions_aux_const _ _)))
  have rn (j k) : rationalFunctions_aux_rel M (N j k) (N j k) := by
    obtain ⟨_,reg,eq⟩ := (rationalFunctions (K := ℂ) M).1 (N j k) (fixed j k)
    have rel := rationalFunctions_aux_toRel reg
    rw [eq] at rel
    exact rel
  have sz : (H.Y ψ ω).rank ≤ Y.rank := by
    let u : {f : R // Sum.inr f ∉ O} → R := Subtype.val
    have eq : H.YAfter ψ ω O = Y.submatrix u u := by
      ext a b
      rw [rankStableGraph_aux_entry]
      simp only [Y,fewMixedObjects_aux_Y,fewMixedObjects_aux_P,fewMixedObjects_aux_Q,
        S,Matrix.submatrix_apply,Matrix.sub_apply,Matrix.mul_diagonal,Matrix.diagonal_mul,
        ΨAfter,← deletingObjects_aux_keep,u,keptLeaf,id_eq]
    rw [← stable,eq]
    exact rank_submatrix_le _ _ _
  refine fewMixedObjects_aux_mem (H.Y ψ ω) Y
    ((atObject (H.Q ψ ω) o - atObject H.P o * N).col i)
    ((atObject Q o - atObject P o * N).col i) ry ?_ sz (theta i)
  intro x
  rw [Matrix.col_apply,Matrix.col_apply,Matrix.sub_apply,Matrix.sub_apply,Matrix.mul_apply,
    Matrix.mul_apply,Fin.sum_univ_two,Fin.sum_univ_two,sub_eq_add_neg,sub_eq_add_neg]
  let y := ![(o,false),(o,true)]
  exact rationalFunctions_aux_add (rq x (y i)) (rationalFunctions_aux_neg (rationalFunctions_aux_add
    (rationalFunctions_aux_mul (rp x (y 0)) (rn 0 i)) (rationalFunctions_aux_mul (rp x (y 1)) (rn 1 i))))

private theorem fewMixedObjects_aux_loss (χ : AddChar G ℂ) :
    ((H.T χ)⁻¹ - (deletingObjects_aux_B H χ O)⁻¹).rank ≤ 4 * O.ncard := by
  let A := H.T χ
  let B := deletingObjects_aux_B H χ O
  have ha := (characterSumsOfPfaffians_aux_inverse H χ).1
  have hb := deletingObjects_aux_unit H χ O
  have eq : A⁻¹ - B⁻¹ = B⁻¹ * (B - A) * A⁻¹ := by
    rw [Matrix.mul_sub,B.nonsing_inv_mul hb,Matrix.sub_mul,Matrix.one_mul,
      Matrix.mul_assoc,A.mul_nonsing_inv ha,Matrix.mul_one]
  change (A⁻¹ - B⁻¹).rank ≤ _
  rw [eq]
  refine (rank_mul_le_left _ _).trans ((rank_mul_le_right _ _).trans ?_)
  let D : Matrix (O × Bool) (Node E R) H.𝔽 := Matrix.of fun i ↦ Pi.single (i.1.val,i.2) 1
  have zero (x) (h : D *ᵥ x = 0) (i : Node E R) (m : i.1 ∈ O) : x i = 0 := by
    simpa [D,mulVec] using congrFun h (⟨i.1,m⟩,i.2)
  refine (Equality.rank_restrict _ D D ?_).trans ?_
  · intro x y hx hy
    unfold mulVec dotProduct
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    by_cases a : i.1 ∈ O
    · rw [zero x hx i a,zero_mul]
    apply mul_eq_zero_of_right
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    by_cases b : j.1 ∈ O
    · rw [zero y hy j b,mul_zero]
    simp [B,A,deletingObjects_aux_B,a,b]
  rw [Fintype.card_prod,Fintype.card_bool,Set.ncard_eq_toFinset_card',Set.toFinset_card]
  omega

open private Equality.no_entry from GroupOptimization.DeltaModularIP.Shared.Flow.Restrict

private theorem fewMixedObjects_aux_support [Field K] [Fintype I]
    (A : Matrix (State I) (State I) K) (S : State I → Prop)
    (closed : ∀ x y, A x y ≠ 0 → S x → S (Shared.Flow.mate y))
    (d : DecidableEq (State I)) :
    letI := d
    IsUnit A.det → ∀ x y, S (Shared.Flow.mate x) → A⁻¹ x y ≠ 0 → S y := by
  revert d
  let dec : DecidableEq (State I) := inferInstance
  intro d
  obtain rfl := Subsingleton.elim d dec
  intro unit x y h m
  exact by_contra fun n ↦ m (Equality.no_entry A unit S closed h n)

private def fewMixedObjects_aux_live (x : Node E R) :=
  x.1 ∈ O ∨ differenceOfBoundedRank_aux_reach H Set.univ O (.inl x)

omit [Fintype V] [AddCommGroup G] [Fintype G] in
private theorem fewMixedObjects_aux_source (f : R) :
    fewMixedObjects_aux_live H O (mate (leaf f)) := by
  by_cases ho : Sum.inr f ∈ O
  · exact Or.inl ho
  let : Fintype ↥(Set.univ : Set R) := @Subtype.fintype _ _ (fun _ ↦ Classical.propDecidable _) inferInstance
  exact Or.inr (.start (Finset.mem_image.mpr ⟨⟨f,Set.mem_univ _⟩,Finset.mem_univ _,rfl⟩)
    ((differenceOfBoundedRank_aux_out O _).mpr ho))

omit [Fintype V] [Fintype G] in
private theorem fewMixedObjects_aux_reach (χ : AddChar G ℂ) (x y : Node E R)
    (a : fewMixedObjects_aux_live H O (mate x))
    (m : (deletingObjects_aux_B H χ O)⁻¹ x y ≠ 0) :
    fewMixedObjects_aux_live H O y := by
  refine fewMixedObjects_aux_support (deletingObjects_aux_B H χ O) (fewMixedObjects_aux_live H O)
    ?_ _ (deletingObjects_aux_unit H χ O) x y a m
  intro i j h r
  by_cases e : j = mate i
  · change fewMixedObjects_aux_live H O (mate j)
    rwa [e,walkDigraph_aux_mate]
  have keep : i.1 ∉ O ∧ j.1 ∉ O := by
    by_contra n
    exact h (by simp [deletingObjects_aux_B,e,n])
  have t : H.Turn i j := by
    by_cases l : H.Transition i j
    · exact l.1
    by_cases k : H.Transition j i
    · exact ⟨k.1.2.1,k.1.1,k.1.2.2.1.symm,by rw [k.1.2.2.2,neg_neg]⟩
    have f : i ≠ mate j := fun g ↦ e (by rw [g,walkDigraph_aux_mate])
    exact (h (by simp [deletingObjects_aux_B,T,IsLink,e,f,l,k])).elim
  exact Or.inr (differenceOfBoundedRank_aux_step H Set.univ O (r.resolve_left keep.1)
    (y := mate j) (by rwa [walkDigraph_aux_mate]) keep.2)

-- Use I.10 on H. After a nonempty deletion the padded matrix keeps
-- the original variables and isolated baselines, so use the inverse
-- support lemma with the set of nodes reachable in the remaining graph.
private theorem fewMixedObjects_aux_leaf (χ : AddChar G ℂ) (f : R) (y : Node E R)
    (nz : (deletingObjects_aux_B H χ O)⁻¹ (leaf f) y ≠ 0) :
    fewMixedObjects_aux_live H O y := by
  by_cases e : O = ∅
  case neg => exact fewMixedObjects_aux_reach H O χ _ _ (fewMixedObjects_aux_source H O f) nz
  subst O
  have eq : deletingObjects_aux_B H χ ∅ = H.T χ := by ext x z; simp [deletingObjects_aux_B]
  rw [eq] at nz
  obtain ⟨π,⟨ne,ch⟩,s,t⟩ := not_not.mp (mt ((walkExpansion H χ).2 f y).2 nz)
  let : Fintype ↥(Set.univ : Set R) := @Subtype.fintype _ _ (fun _ ↦ Classical.propDecidable _) inferInstance
  right
  apply Equality.Access.of_walk (s := .inl (mate (leaf f)))
    (Finset.mem_image.mpr ⟨⟨f,Set.mem_univ _⟩,Finset.mem_univ _,rfl⟩)
  rw [List.head?_eq_some_head ne] at s
  rw [List.getLast?_eq_getLast_of_ne_nil ne] at t
  refine ⟨⟨π,ne,ch⟩,Option.some.inj s,Option.some.inj t,?_⟩
  intro v _
  apply (differenceOfBoundedRank_aux_out ∅ v).mpr
  cases v <;> simp [Retained]

private theorem fewMixedObjects_aux_ignore (χ : AddChar G ℂ)
    (d : Derivation ℂ H.𝔽 H.𝔽)
    (zero : ∀ x y, fewMixedObjects_aux_live H O x → fewMixedObjects_aux_live H O y →
      d (deletingObjects_aux_B H χ O x y) = 0)
    (f : R) (y : Node E R) (hy : fewMixedObjects_aux_live H O (mate y)) :
    d ((deletingObjects_aux_B H χ O)⁻¹ (leaf f) y) = 0 := by
  let A := deletingObjects_aux_B H χ O
  have unit := deletingObjects_aux_unit H χ O
  have sk : Aᵀ = -A := Matrix.ext (deletingObjects_aux_symm H χ O)
  have inv := Equality.skew_inverse A sk unit
  change A⁻¹.map d (leaf f) y = 0
  rw [Equality.derive_inv _ _ unit,Matrix.neg_apply,neg_eq_zero,Matrix.mul_apply]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  by_cases yj : A⁻¹ y j = 0
  · have eq : A⁻¹ j y = -A⁻¹ y j := congrArg (fun T ↦ T y j) inv
    exact mul_eq_zero_of_right _ (eq.trans (by rw [yj,neg_zero]))
  have bj := fewMixedObjects_aux_reach H O χ _ _ hy yj
  apply mul_eq_zero_of_left
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  by_cases xi : A⁻¹ (leaf f) i = 0
  · rw [xi,zero_mul]
  exact mul_eq_zero_of_right _ (zero i j (fewMixedObjects_aux_leaf H O χ f i xi) bj)

private theorem fewMixedObjects_aux_off (a : H.Link) (ha : a ∈ H.transitions)
    (block : ¬ (differenceOfBoundedRank_aux_reach H Set.univ O (.inl a.val.1) ∧
      differenceOfBoundedRank_aux_reach H Set.univ O (.inl a.val.2))) :
    ∃ d : Derivation ℂ H.𝔽 H.𝔽, (∀ f, d f = diff a f) ∧
      ∀ χ f y, fewMixedObjects_aux_live H O (mate y) →
        d ((deletingObjects_aux_B H χ O)⁻¹ (leaf f) y) = 0 := by
  obtain ⟨d,eq,t⟩ := variationIdentity_aux_link H a
  refine ⟨d,eq,fun χ ↦ fewMixedObjects_aux_ignore H O χ d ?_⟩
  intro x y hx hy
  have miss : ¬ (y = mate x ∨ (x.1 ∉ O ∧ y.1 ∉ O)) ∨
      (¬ (x = a.val.1 ∧ y = a.val.2) ∧ ¬ (x = a.val.2 ∧ y = a.val.1)) := by
    refine or_iff_not_imp_left.mpr fun h ↦ ?_
    have n := (characterSumsOfPfaffians_aux_end H a.val.1).1
    have ne : a.val.2 ≠ mate a.val.1 := fun e ↦ n (e ▸ (show H.Turn a.val.1 a.val.2 from ha.1))
    have ne' : a.val.1 ≠ mate a.val.2 := fun e ↦ ne (by rw [e,walkDigraph_aux_mate])
    constructor
    · rintro ⟨rfl,rfl⟩
      obtain ⟨p,q⟩ := (not_not.mp h).resolve_left ne
      exact block ⟨hx.resolve_left p,hy.resolve_left q⟩
    rintro ⟨rfl,rfl⟩
    obtain ⟨p,q⟩ := (not_not.mp h).resolve_left ne'
    exact block ⟨hy.resolve_left q,hx.resolve_left p⟩
  rw [deletingObjects_aux_B,Matrix.of_apply]
  split
  · rename_i e
    obtain ⟨u,v⟩ := miss.resolve_left (not_not.mpr e)
    change (H.T χ).map d x y = _
    rw [t]
    simp only [wedge,Matrix.sub_apply,vecMulVec_apply,Pi.smul_apply,smul_eq_mul,Pi.single_apply]
    split_ifs <;> simp_all only [mul_zero,zero_mul,sub_self,not_true_eq_false,and_self]
  exact map_zero _

-- Both the change of P and the change of Y take values in the sum of
-- the two error spaces for P and Q. Its dimension costs at most 8|O|.
private def fewMixedObjects_aux_error :=
  Equality.space (H.P - fewMixedObjects_aux_P H O) ⊔
    Equality.space (H.Q ψ ω - fewMixedObjects_aux_Q H ψ ω O)

private theorem fewMixedObjects_aux_dim :
    finrank H.𝔽 (fewMixedObjects_aux_error H ψ ω O) ≤ 8 * O.ncard := by
  have p : (H.P - fewMixedObjects_aux_P H O).rank ≤ 4 * O.ncard :=
    (Matrix.rank_submatrix_le ((H.T 1)⁻¹ - (deletingObjects_aux_B H 1 O)⁻¹) leaf id).trans (fewMixedObjects_aux_loss H O 1)
  have z : (H.Q ψ ω - fewMixedObjects_aux_Q H ψ ω O).rank ≤ 4 * O.ncard := by
    unfold PortGraph.Q fewMixedObjects_aux_Q
    rw [← Matrix.mul_sub]
    exact (rank_mul_le_right _ _).trans ((Matrix.rank_submatrix_le ((H.T ψ)⁻¹ - (deletingObjects_aux_B H ψ O)⁻¹) leaf id).trans
      (fewMixedObjects_aux_loss H O ψ))
  exact (Equality.dim_sum _ _).trans ((Nat.add_le_add p z).trans (by omega))

omit [Fintype V] [Fintype G] in
private theorem fewMixedObjects_aux_space :
    Equality.space (fewMixedObjects_aux_Y H ψ ω O) ≤
      Equality.space (H.Y ψ ω) ⊔ fewMixedObjects_aux_error H ψ ω O := by
  apply Equality.space_le
  intro j
  let d := algebraMap ℂ H.𝔽 (if j ∈ H.A then ↑ω else (↑ω⁻¹ : ℂ))
  let A := H.P - fewMixedObjects_aux_P H O
  let B := H.Q ψ ω - fewMixedObjects_aux_Q H ψ ω O
  have eq : (fewMixedObjects_aux_Y H ψ ω O).col j =
      (H.Y ψ ω).col j + (d • B.col (leaf j) - A.col (leaf j)) := by
    ext i
    simp only [fewMixedObjects_aux_Y,A,B,d,PortGraph.Y,PortGraph.Q,PortGraph.P,S,PortGraph.Ψ,
      Matrix.col_apply,Matrix.submatrix_apply,Matrix.sub_apply,Matrix.mul_diagonal,
      Matrix.diagonal_mul,id_eq,Pi.add_apply,Pi.smul_apply,Pi.sub_apply,smul_eq_mul]
    ring
  rw [eq]
  apply Submodule.add_mem _ (Submodule.mem_sup_left (Equality.col_mem _ _))
  exact Submodule.mem_sup_right (Submodule.sub_mem _
    (Submodule.smul_mem _ _ (Submodule.mem_sup_right (Equality.col_mem B _)))
    (Submodule.mem_sup_left (Equality.col_mem A _)))

private theorem fewMixedObjects_aux_dTheta {U : Type} [Fintype U] [Field K] [Algebra ℂ K]
    (d : Derivation ℂ K K) (Y : Matrix U U K) (P Q : Matrix U (Fin 2) K)
    (N : Matrix (Fin 2) (Fin 2) K) (h : ∀ i, (Q - P*N).col i ∈ Equality.space Y)
    (zy : Y.map d = 0) (zp : P.map d = 0) (zq : Q.map d = 0) :
    ∀ i, (P * N.map d).col i ∈ Equality.space Y := by
  obtain ⟨U,e⟩ := matrixOfObject_aux_lift Y P Q N h
  have eq : (P * N + Y * U).map d = (P * N).map d + (Y * U).map d := by
    ext
    simp
  rw [e,eq,Equality.derive_mul,Equality.derive_mul,zy,zp,Matrix.zero_mul,Matrix.zero_mul,
    zero_add,zero_add,add_eq_zero_iff_eq_neg] at zq
  intro i
  rw [zq]
  exact ⟨-(U.map d).col i,by rw [mulVecLin_apply,mulVec_neg]; rfl⟩

omit [Fintype V] [Fintype G] in
private theorem fewMixedObjects_aux_change (o : Object E R) (D : Matrix (Fin 2) (Fin 2) H.𝔽)
    (h : ∀ i, (atObject (fewMixedObjects_aux_P H O) o * D).col i ∈
      Equality.space (fewMixedObjects_aux_Y H ψ ω O)) (i : Fin 2) :
    bar (H.Y ψ ω) ((atObject H.P o * D).col i) ∈
      (fewMixedObjects_aux_error H ψ ω O).map (bar (H.Y ψ ω)) := by
  let A := atObject H.P o
  let B := atObject (fewMixedObjects_aux_P H O) o
  let W := fewMixedObjects_aux_error H ψ ω O
  let Z := H.Y ψ ω
  have sub : Equality.space (A-B) ≤ W :=
    Equality.space_le _ (fun j ↦ Submodule.mem_sup_left
      (Equality.col_mem (H.P - fewMixedObjects_aux_P H O) (![(o,false),(o,true)] j)))
  have mem : ((A-B) * D).col i ∈ W := sub ⟨D.col i,rfl⟩
  obtain ⟨x,hx,y,hy,eq⟩ := Submodule.mem_sup.mp (fewMixedObjects_aux_space H ψ ω O (h i))
  change x + y = (B * D).col i at eq
  refine ⟨((A-B)*D).col i + y,W.add_mem mem hy,?_⟩
  have z : bar Z x = 0 := (Submodule.Quotient.mk_eq_zero _).mpr hx
  change bar Z _ = bar Z ((A * D).col i)
  rw [Matrix.sub_mul,show (A*D - B*D).col i = (A*D).col i - (B*D).col i from rfl,
    ← eq,map_add,map_sub,map_add,z,zero_add,sub_add_cancel]

private theorem fewMixedObjects_aux_drop (o : Object E R) (N : Matrix (Fin 2) (Fin 2) H.𝔽)
    (nz : N ≠ 0)
    (h : ∀ i, (atObject (fewMixedObjects_aux_Q H ψ ω O) o -
      atObject (fewMixedObjects_aux_P H O) o * H.Θ ψ ω o).col i ∈
      Equality.space (fewMixedObjects_aux_Y H ψ ω O))
    (d : Derivation ℂ H.𝔽 H.𝔽) (dn : (H.Θ ψ ω o).map d = N)
    (ignore : ∀ χ f y, fewMixedObjects_aux_live H O (mate y) →
        d ((deletingObjects_aux_B H χ O)⁻¹ (leaf f) y) = 0) :
    ∃ D : Matrix (Fin 2) (Fin 2) H.𝔽, D ≠ 0 ∧
      ∀ i, (atObject (fewMixedObjects_aux_P H O) o * D).col i ∈
        Equality.space (fewMixedObjects_aux_Y H ψ ω O) := by
  let P := fewMixedObjects_aux_P H O
  let Q := fewMixedObjects_aux_Q H ψ ω O
  let Y := fewMixedObjects_aux_Y H ψ ω O
  let x : Fin 2 → Node E R := ![(o,false),(o,true)]
  by_cases live : ∀ i, fewMixedObjects_aux_live H O (x i)
  · have ly (i) : fewMixedObjects_aux_live H O (mate (x i)) := by
      fin_cases i
      · exact live 1
      exact live 0
    have zp : (atObject P o).map d = 0 := by
      ext f i
      exact ignore 1 f _ (ly i)
    have zq : (atObject Q o).map d = 0 := by
      ext f i
      change d ((H.S ω * (deletingObjects_aux_B H ψ O)⁻¹.submatrix leaf id) f (x i)) = 0
      simp [S,Derivation.leibniz,ignore ψ f _ (ly i)]
    have zy : Y.map d = 0 := by
      ext f g
      simp [Y,fewMixedObjects_aux_Y,fewMixedObjects_aux_P,fewMixedObjects_aux_Q,S,Derivation.leibniz,
        ignore 1 f _ (fewMixedObjects_aux_source H O g),ignore ψ f _ (fewMixedObjects_aux_source H O g)]
    exact ⟨N,nz,by rw [← dn]; exact fewMixedObjects_aux_dTheta d Y _ _ _ h zy zp zq⟩
  push Not at live
  obtain ⟨i,no⟩ := live
  have zero : (atObject P o).col i = 0 := by
    ext f
    by_contra n
    exact no (fewMixedObjects_aux_leaf H O 1 f (x i) n)
  let D : Matrix (Fin 2) (Fin 2) H.𝔽 := Matrix.of fun j _ ↦ if j = i then 1 else 0
  refine ⟨D,fun e ↦ ?_,fun j ↦ ?_⟩
  · have := congrArg (fun M ↦ M i i) e
    simp [D] at this
  have e : (atObject P o * D).col j = 0 := by
    ext f
    simpa [Matrix.mul_apply,D] using congrFun zero f
  rw [e]
  exact Submodule.zero_mem _

private theorem fewMixedObjects_aux_isolate (q : ℕ) (hq : H.PackingAtMost q)
    (hY : (H.Y ψ ω).rank ≤ 4 * c G) (o : Object E R)
    (hit : ∀ v ∈ H.X ψ ω o, ∀ x y, H.Transition x y → H.vertex x = v → H.Bad (H.Ξ ψ ω o) x y) :
    ∃ O : Set (Object E R), O.ncard ≤ b₀ G q ∧
      ∀ a ∈ H.transitions, H.vertex a.val.1 ∈ H.X ψ ω o →
        ¬ (differenceOfBoundedRank_aux_reach H Set.univ O (.inl a.val.1) ∧
          differenceOfBoundedRank_aux_reach H Set.univ O (.inl a.val.2)) := by
  have dim : finrank H.𝔽 (H.Ξ ψ ω o) ≤ 4 * c G + 2 :=
    (Equality.dim_sum _ _).trans (Nat.add_le_add hY
      ((Matrix.rank_le_card_width (atObject H.P o)).trans_eq (Fintype.card_fin 2)))
  obtain ⟨O,small,cut⟩ := (cuttingDependentLinks H q hq (4 * c G + 2) _ dim).1
  refine ⟨O,small,?_⟩
  rintro a ha v ⟨l,r⟩
  obtain ⟨w,hw,m⟩ := fewMixedObjects_aux_splice H O _ _ ha.1 l r
  apply cut _ hw _ m
  apply fewMixedObjects_aux_bad H _ _ ha.1.1
  intro y t free
  exact hit _ v _ _ ⟨t,ha.2⟩ rfl (cuttingDependentLinks_aux_free _ _ _ free)

open Finset

omit [Fintype V] [Fintype G] in
private theorem fewMixedObjects_aux_near (A : Set (Object E R))
    (lim : ∀ v, {o ∈ A | v ∈ H.X ψ ω o}.ncard ≤ 4) :
    ∃ B : Finset A, B.card ≤ 8 * O.ncard ∧ ∀ o : A, o ∉ B →
      ∀ i j, ∀ a ∈ H.incidentTransitions O, ¬ Involves (H.Θ ψ ω o.val i j) a := by
  let F := fun v ↦ univ.filter (fun o : A ↦ v ∈ H.X ψ ω o.val)
  have size (v) : (F v).card ≤ 4 := by
    have sub : Subtype.val '' (↑(F v) : Set A) ⊆ {o ∈ A | v ∈ H.X ψ ω o} := by
      rintro _ ⟨o,m,rfl⟩
      exact ⟨o.property,(mem_filter.mp m).2⟩
    have le := (Set.ncard_le_ncard sub).trans (lim v)
    rwa [Set.ncard_image_of_injective _ Subtype.val_injective,Set.ncard_coe_finset] at le
  let g := fun z : O × Bool ↦ F (H.vertex (z.1.val,z.2))
  refine ⟨univ.biUnion g,card_biUnion_le.trans ?_,?_⟩
  · refine (sum_le_sum (fun i _ ↦ size (H.vertex (i.1.val,i.2)))).trans ?_
    rw [sum_const,smul_eq_mul,card_univ,Fintype.card_prod,Fintype.card_bool,
      Set.ncard_eq_toFinset_card',Set.toFinset_card]
    omega
  intro o out i j a ha m
  apply out
  have h : H.vertex a.val.1 ∈ H.X ψ ω o.val := ⟨a,ha.1,rfl,i,j,m⟩
  rcases ha.2 with l|r
  · exact mem_biUnion.mpr ⟨(⟨_,l⟩,a.val.1.2),mem_univ _,mem_filter.mpr ⟨mem_univ _,h⟩⟩
  rw [ha.1.1.2.2.1] at h
  exact mem_biUnion.mpr ⟨(⟨_,r⟩,a.val.2.2),mem_univ _,mem_filter.mpr ⟨mem_univ _,h⟩⟩

private theorem fewMixedObjects_aux_bound (A : Set (Object E R)) (hA : H.Joint ψ ω A)
    (T : Finset A)
    (drop : ∀ o ∈ T, ∃ D : Matrix (Fin 2) (Fin 2) H.𝔽, D ≠ 0 ∧
      ∀ i, (atObject (fewMixedObjects_aux_P H O) o.val * D).col i ∈
        Equality.space (fewMixedObjects_aux_Y H ψ ω O)) :
    T.card ≤ 8 * O.ncard := by
  let v := fun p : A × Fin 2 ↦ bar (H.Y ψ ω) ((atObject H.P p.1.val).col p.2)
  have li : LinearIndependent H.𝔽 v := by
    let f : A × Fin 2 → A × Bool := fun p ↦ (p.1,![false,true] p.2)
    have inj : Function.Injective f := by
      rintro ⟨a,i⟩ ⟨b,j⟩ h
      fin_cases i <;> fin_cases j <;> simp [f] at h ⊢ <;> assumption
    have ident : v = (fun p : A × Bool ↦ bar (H.Y ψ ω) (H.P.col (p.1.val,p.2))) ∘ f := by
      funext ⟨a,i⟩
      fin_cases i <;> rfl
    rw [ident]
    exact hA.2.comp f inj
  let S := (fewMixedObjects_aux_error H ψ ω O).map (bar (H.Y ψ ω))
  have dim : finrank H.𝔽 S ≤ 8 * O.ncard :=
    (Submodule.finrank_map_le _ _).trans (fewMixedObjects_aux_dim H ψ ω O)
  have all (o : A) : ∃ D : Matrix (Fin 2) (Fin 2) H.𝔽, (o ∈ T → D ≠ 0) ∧
      ∀ i, (atObject (fewMixedObjects_aux_P H O) o.val * D).col i ∈
        Equality.space (fewMixedObjects_aux_Y H ψ ω O) := by
    by_cases m : o ∈ T
    · obtain ⟨D,h,l⟩ := drop o m
      exact ⟨D,fun _ ↦ h,l⟩
    exact ⟨0,fun h ↦ (m h).elim,by simp⟩
  choose D nz mem using all
  have count := matrixOfObject_aux_count v li D S (by
    intro o i
    have h := fewMixedObjects_aux_change H ψ ω O o.val _ (mem o) i
    rw [matrixOfObject_aux_mul] at h
    exact h)
  rw [← Set.ncard_coe_finset]
  exact (Set.ncard_le_ncard (t := {o | D o ≠ 0}) (fun i h ↦ nz i h)).trans (count.trans dim)

private theorem fewMixedObjects_aux_degree (q : ℕ) (hq : H.PackingAtMost q)
    (hG : 2 ≤ Fintype.card G) (ρ : G) (hρ : H.Missing ρ) (hψ : ψ ≠ 1)
    (hY : (H.Y ψ ω).rank ≤ 4 * c G)
    (stable : ∀ O : Set (Object E R), O.ncard ≤ b₀ G q →
      (H.YAfter ψ ω O).rank = (H.Y ψ ω).rank)
    (A : Set (Object E R)) (hA : H.Joint ψ ω A) (o : A) :
    (univ.filter fun j : A ↦ ¬ Disjoint (H.X ψ ω o.val) (H.X ψ ω j.val)).card ≤
      16 * b₀ G q := by
  have loc := whereMatrixVaries H q hq hG ρ hρ ψ hψ ω hY stable
  obtain ⟨O,size,block⟩ := fewMixedObjects_aux_isolate H ψ ω q hq hY o.val
    (loc.2.1 _ (hA.1 _ o.property))
  obtain ⟨B,small,fixed⟩ := fewMixedObjects_aux_near H ψ ω O A (loc.1 A hA)
  let F := univ.filter fun j : A ↦ ¬ Disjoint (H.X ψ ω o.val) (H.X ψ ω j.val)
  have bound : (F \ B).card ≤ 8 * O.ncard := by
    apply fewMixedObjects_aux_bound H ψ ω O A hA
    intro j hj
    obtain ⟨m,n⟩ := mem_sdiff.mp hj
    obtain ⟨v,hv,a,t,e,i,k,nz⟩ := Set.not_disjoint_iff.mp (mem_filter.mp m).2
    obtain ⟨d,hd,ignore⟩ := fewMixedObjects_aux_off H O a t (block a t (e.symm ▸ hv))
    have h := ((matrixOfObject H q hq hG ρ hρ ψ hψ ω hY).1 _ (hA.1 _ j.property)).1
    have z : (H.Θ ψ ω j.val).map d ≠ 0 := by
      intro he
      apply nz
      rw [← hd]
      exact congrArg (fun M ↦ M i k) he
    exact fewMixedObjects_aux_drop H ψ ω O j.val _ z
      (fewMixedObjects_aux_specialize H ψ ω O _ _ h (stable O size) (fixed j n)) d rfl ignore
  change F.card ≤ _
  have := card_sdiff_add_card_inter F B
  have := card_le_card (inter_subset_right (s₁ := F) (s₂ := B))
  omega

end

/-- Lemma I.22 (Few mixed objects). In the rank-stable graph H♮ of Lemma I.17,
a family of mixed objects with all projected columns independent has size
at most q(21b₀ + 1). -/
theorem fewMixedObjects [Fintype V] [Fintype E] [Fintype R] [AddCommGroup G] [Fintype G]
    (H : PortGraph V E R G) (q : ℕ) (hq : H.PackingAtMost q) (hG : 2 ≤ Fintype.card G)
    (ρ : G) (hρ : H.Missing ρ) (ψ : AddChar G ℂ) (hψ : ψ ≠ 1)
    (ω : ℂˣ) (hY : (H.Y ψ ω).rank ≤ 4 * c G)
    (stable : ∀ O : Set (Object E R), O.ncard ≤ b₀ G q →
      (H.YAfter ψ ω O).rank = (H.Y ψ ω).rank)
    (𝓘 : Set (Object E R)) (mixed : ∀ o ∈ 𝓘, H.Mixed ψ ω o) (joint : H.Joint ψ ω 𝓘) :
    𝓘.ncard ≤ q * (21 * b₀ G q + 1) := by
  let X := fun i : 𝓘 ↦ H.X ψ ω i.val
  let F := fun i ↦ Finset.univ.filter (fun j ↦ ¬ Disjoint (X i) (X j))
  have lim (i) : (F i).card ≤ 16 * b₀ G q :=
    fewMixedObjects_aux_degree H ψ ω q hq hG ρ hρ hψ hY stable 𝓘 joint i
  have loc := whereMatrixVaries H q hq hG ρ hρ ψ hψ ω hY stable
  have bound : Fintype.card 𝓘 ≤ q * (16 * b₀ G q + 1) := by
    by_contra! size
    obtain ⟨e,h⟩ := cuttingDependentLinks_aux_greedy q _ F (by
      intro A ne
      obtain ⟨i,m⟩ := ne
      refine ⟨i,m,insert i (F i),(Finset.card_insert_le ..).trans (Nat.add_le_add_right (lim i) _),
        Finset.mem_insert_self ..,?_⟩
      intro j _ out
      have a : j ∉ F i := fun t ↦ out (Finset.mem_insert_of_mem t)
      exact ⟨a,fun t ↦ a (Finset.mem_filter.mpr ⟨Finset.mem_univ _,fun d ↦ (Finset.mem_filter.mp t).2 d.symm⟩)⟩) size
    choose C u sub using fun i ↦ loc.2.2 _ (mixed _ (e i).property)
    apply hq
    refine ⟨C,u,fun i j n ↦ Disjoint.mono (sub i) (sub j) ?_⟩
    exact by_contra fun d ↦ h n (Finset.mem_filter.mpr ⟨Finset.mem_univ _,d⟩)
  rw [Set.ncard_eq_toFinset_card',Set.toFinset_card]
  exact bound.trans (Nat.mul_le_mul_left q (by omega))

end GroupOptimization.DeltaModularIP.Cut
end
