import GroupOptimization.DeltaModularIP.CutTheoremForSignedGraphs.DiagonalProduct
import GroupOptimization.DeltaModularIP.CutTheoremForSignedGraphs.DifferenceOfBoundedRankHelpers
import GroupOptimization.DeltaModularIP.CutTheoremForSignedGraphs.FailedTest
import GroupOptimization.DeltaModularIP.CutTheoremForSignedGraphs.FormsOnSubspaces
import GroupOptimization.DeltaModularIP.CutTheoremForSignedGraphs.MengerInWalkDigraph
import GroupOptimization.DeltaModularIP.CutTheoremForSignedGraphs.RankFromDisjointPaths
import GroupOptimization.DeltaModularIP.CutTheoremForSignedGraphs.RationalFunctions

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

variable [Fintype E] [Fintype R] [AddCommGroup G] (H : PortGraph V E R G)

omit [Fintype E] [AddCommGroup G] in
private theorem differenceOfBoundedRank_aux_dot (L : Set R) (a : L → H.𝔽) (b : R → H.𝔽) :
    H.extend L a ⬝ᵥ b = a ⬝ᵥ (fun i ↦ b i.val) := by
  let g := fun x ↦ H.extend L a x * b x
  have eq : ∑ i : L, g i.val = ∑ i, g i := by
    rw [← Finset.sum_subtype (Finset.univ.filter (fun z ↦ z ∈ L)) (by simp) g]
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro i _ hi
    have n : i ∉ L := by simpa using hi
    simp [g,extend,n]
  change ∑ i, g i = _
  rw [← eq]
  simp [g,extend,dotProduct]

omit [Fintype E] [AddCommGroup G] in
private theorem differenceOfBoundedRank_aux_block (L N : Set R)
    (a : L → H.𝔽) (b : N → H.𝔽) (M : Matrix R R H.𝔽) :
    H.extend L a ⬝ᵥ M *ᵥ H.extend N b =
      a ⬝ᵥ (M.submatrix Subtype.val Subtype.val) *ᵥ b := by
  rw [differenceOfBoundedRank_aux_dot]
  apply congrArg (a ⬝ᵥ ·)
  funext i
  change M i.val ⬝ᵥ H.extend N b = _
  rw [dotProduct_comm,differenceOfBoundedRank_aux_dot,dotProduct_comm]
  rfl

private theorem differenceOfBoundedRank_aux_law (L N : Set R) (a : L → H.𝔽) (b : N → H.𝔽)
    (M : Matrix R R H.𝔽) (ψ : AddChar G ℂ) (s : H.𝔽)
    (h : ∀ i ∈ L, ∀ j ∈ N, M i j = H.Ψ 1 i j - s * H.Ψ ψ i j) :
    H.extend L a ⬝ᵥ M *ᵥ H.extend N b =
      H.form 1 (H.extend L a) (H.extend N b) - s * H.form ψ (H.extend L a) (H.extend N b) := by
  have e : M.submatrix (Subtype.val : L → R) (Subtype.val : N → R) =
      (H.Ψ 1 - s • H.Ψ ψ).submatrix Subtype.val Subtype.val := by
    ext i j
    exact h _ i.property _ j.property
  rw [differenceOfBoundedRank_aux_block,e,← differenceOfBoundedRank_aux_block,
    Matrix.sub_mulVec,Matrix.smul_mulVec,dotProduct_sub,dotProduct_smul,smul_eq_mul]
  rfl

omit [Fintype E] [AddCommGroup G] in
private theorem differenceOfBoundedRank_aux_control [Fintype G]
    (YA : Submodule H.𝔽 (H.A → H.𝔽)) (YB : Submodule H.𝔽 (H.B → H.𝔽))
    (hA : finrank H.𝔽 ((H.A → H.𝔽) ⧸ YA) < c G)
    (hB : finrank H.𝔽 ((H.B → H.𝔽) ⧸ YB) < c G)
    (M : Matrix R R H.𝔽) (sk : Mᵀ = -M)
    (aa : ∀ a ∈ YA, ∀ b ∈ YA, H.extend H.A a ⬝ᵥ M *ᵥ H.extend H.A b = 0)
    (bb : ∀ a ∈ YB, ∀ b ∈ YB, H.extend H.B a ⬝ᵥ M *ᵥ H.extend H.B b = 0)
    (ab : ∀ a ∈ YA, ∀ b ∈ YB, H.extend H.A a ⬝ᵥ M *ᵥ H.extend H.B b = 0) :
    M.rank ≤ 4 * c G := by
  let r (L : Set R) : (R → H.𝔽) →ₗ[H.𝔽] (L → H.𝔽) :=
    { toFun := fun v i ↦ v i.val
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  let F := (YA.mkQ.comp (r H.A)).prod (YB.mkQ.comp (r H.B))
  have cod : finrank H.𝔽 ((R → H.𝔽) ⧸ LinearMap.ker F) ≤ 2 * c G := by
    rw [F.quotKerEquivRange.finrank_eq]
    apply (LinearMap.range F).finrank_le.trans
    rw [Module.finrank_prod]
    omega
  have split (u : R → H.𝔽) : u = H.extend H.A (r H.A u) + H.extend H.B (r H.B u) := by
    ext i
    by_cases hi : i ∈ H.A <;> simp [PortGraph.B,extend,hi,r]; rfl
  have mem (u) (hu : u ∈ LinearMap.ker F) : r H.A u ∈ YA ∧ r H.B u ∈ YB := by
    have hz := LinearMap.mem_ker.mp hu
    exact ⟨(Submodule.Quotient.mk_eq_zero YA).mp (congrArg Prod.fst hz),
      (Submodule.Quotient.mk_eq_zero YB).mp (congrArg Prod.snd hz)⟩
  refine le_trans ((formsOnSubspaces M _ _ _ _ cod cod).2 ?_) (by omega)
  intro u hu v hv
  obtain ⟨a,b⟩ := mem u hu
  obtain ⟨a',b'⟩ := mem v hv
  have ba : H.extend H.B (r H.B u) ⬝ᵥ M *ᵥ H.extend H.A (r H.A v) = 0 := by
    rw [dotProduct_mulVec,← mulVec_transpose,sk,neg_mulVec,neg_dotProduct,dotProduct_comm,
      ab _ a' _ b,neg_zero]
  rw [split u,split v,Matrix.mulVec_add,add_dotProduct,dotProduct_add,dotProduct_add,
    aa _ a _ a',ab _ a _ b',ba,bb _ b _ b']
  simp

end

section

open private Equality.fixed from GroupOptimization.DeltaModularIP.Shared.Flow.Tariff

variable [Fintype V] [Fintype E] [Fintype R] [AddCommGroup G] [Fintype G]
    (H : PortGraph V E R G)

private theorem differenceOfBoundedRank_aux_fixed (ψ : AddChar G ℂ) (s : H.𝔽)
    (YA : Submodule H.𝔽 (H.A → H.𝔽)) (hA : finrank H.𝔽 ((H.A → H.𝔽) ⧸ YA) < c G)
    (big : 10 * c G + 10 < (H.diagonalBlock H.A).rank)
    (h : ∀ a ∈ YA, ∀ b ∈ YA, s * H.form 1 (H.extend H.A a) (H.extend H.A b) =
        H.form ψ (H.extend H.A a) (H.extend H.A b)) :
    ∃ u : ℂ, algebraMap ℂ H.𝔽 u = s := by
  let M := fun χ ↦ (H.Ψ χ).submatrix (Subtype.val : H.A → R) (Subtype.val : H.A → R)
  have low : (s • M 1 - M ψ).rank ≤ 2 * c G := by
    rw [two_mul]
    apply (formsOnSubspaces _ _ _ _ _ hA.le hA.le).2
    intro a ha b hb
    have e := h a ha b hb
    simp only [form,differenceOfBoundedRank_aux_block] at e
    rw [Matrix.sub_mulVec,Matrix.smul_mulVec,dotProduct_sub,dotProduct_smul,smul_eq_mul]
    exact sub_eq_zero.mpr e
  apply (rationalFunctions (K := ℂ) H.transitions).2.1
  intro i hi
  obtain ⟨d,hd,link⟩ := variationIdentity_aux_link H i
  have small (χ) : ((M χ).map d).rank ≤ 2 := by
    let f := fun i : H.A ↦ (leaf i.val : Node E R)
    refine (rank_submatrix_le ((H.T χ)⁻¹.map d) f f).trans ?_
    obtain ⟨unit,sk⟩ := characterSumsOfPfaffians_aux_inverse H χ
    have e := variationIdentity_aux_inverse (K := H.𝔽) _ unit sk d _ _ (link χ)
    change (H.T χ)⁻¹.map d = _ at e
    rw [e]
    exact Equality.rank_wedge _ _
  exact hi ((hd s).symm.trans (Equality.fixed (M 1) (M ψ) s d _ low (small 1) (small ψ)
    (by change _ < (H.diagonalBlock H.A).rank; omega)))

omit [Fintype V] in
private theorem differenceOfBoundedRank_aux_nonzero (L : Set R)
    (D : Submodule H.𝔽 (L → H.𝔽)) (hD : finrank H.𝔽 ((L → H.𝔽) ⧸ D) < c G)
    (big : 10 * c G + 10 < (H.diagonalBlock L).rank) :
    ∃ a ∈ D, ∃ b ∈ D, H.form 1 (H.extend L a) (H.extend L b) ≠ 0 := by
  by_contra! zero
  simp only [form,differenceOfBoundedRank_aux_block] at zero
  have h := (formsOnSubspaces (H.diagonalBlock L) D D _ _ hD.le hD.le).2 zero
  omega

private theorem differenceOfBoundedRank_aux_high (q : ℕ) (hq : H.PackingAtMost q)
    (hG : 2 ≤ Fintype.card G) (ρ : G) (hρ : H.Missing ρ)
    (rankA : 10 * c G + 10 < (H.diagonalBlock H.A).rank)
    (rankB : 10 * c G + 10 < (H.diagonalBlock H.B).rank)
    (ψ : AddChar G ℂ) (hψ : ψ ≠ 1)
    (YA : Submodule H.𝔽 (H.A → H.𝔽)) (YB : Submodule H.𝔽 (H.B → H.𝔽))
    (hA : finrank H.𝔽 ((H.A → H.𝔽) ⧸ YA) < c G)
    (hB : finrank H.𝔽 ((H.B → H.𝔽) ⧸ YB) < c G) (tests : H.FailedTests ψ YA YB) :
    ∃ ω : ℂˣ, (H.Y ψ ω).rank ≤ 4 * c G := by
  let A := H.extend H.A
  let B := H.extend H.B
  have prod := diagonalProduct H q hq hG ρ hρ rankA rankB ψ hψ YA YB hA hB tests
  obtain ⟨a,ha,a',ha',na⟩ := differenceOfBoundedRank_aux_nonzero H H.A YA hA rankA
  obtain ⟨b,hb,b',hb',nb⟩ := differenceOfBoundedRank_aux_nonzero H H.B YB hB rankB
  have nz := mul_ne_zero na nb
  rw [prod _ ha _ ha' _ hb _ hb'] at nz
  have n := right_ne_zero_of_mul nz
  let s := H.form 1 (B b) (B b') / H.form ψ (B b) (B b')
  have ns : s ≠ 0 := div_ne_zero nb n
  have eA (x) (hx : x ∈ YA) (y) (hy : y ∈ YA) :
      s * H.form 1 (A x) (A y) = H.form ψ (A x) (A y) := by
    unfold s
    rw [mul_comm,← mul_div_assoc,div_eq_iff n]
    exact prod _ hx _ hy _ hb _ hb'
  have eB (x) (hx : x ∈ YB) (y) (hy : y ∈ YB) :
      H.form 1 (B x) (B y) = s * H.form ψ (B x) (B y) := by
    apply mul_left_cancel₀ na
    rw [mul_left_comm,← mul_assoc,eA _ ha _ ha']
    exact prod _ ha _ ha' _ hx _ hy
  obtain ⟨u,hu⟩ := differenceOfBoundedRank_aux_fixed H ψ s YA hA rankA eA
  obtain ⟨w,hw⟩ := IsAlgClosed.exists_pow_nat_eq u⁻¹ (n := 2) (by decide)
  have hw' : algebraMap ℂ H.𝔽 w ^ 2 = s⁻¹ := by rw [← map_pow,hw,map_inv₀,hu]
  have nw : w ≠ 0 := by
    intro h
    rw [h,map_zero,zero_pow (by decide : (2 : ℕ) ≠ 0)] at hw'
    exact inv_ne_zero ns hw'.symm
  let ω := Units.mk0 w nw
  let t := algebraMap ℂ H.𝔽 (ω : ℂ)
  have t2 : t ^ 2 = s⁻¹ := hw'
  have tn : t ≠ 0 := ((map_ne_zero (algebraMap ℂ H.𝔽)).mpr nw)
  refine ⟨ω,differenceOfBoundedRank_aux_control H YA YB hA hB _ (variationIdentity_aux_skew H ψ ω)
    ?_ ?_ ?_⟩
  · intro x hx y hy
    rw [differenceOfBoundedRank_aux_law H _ _ _ _ _ ψ s⁻¹,← eA _ hx _ hy,inv_mul_cancel_left₀ ns,sub_self]
    intro i hi j hj
    rw [Y,S,Matrix.sub_apply,Matrix.mul_diagonal,Matrix.diagonal_mul,ite_eq_left hi,ite_eq_left hj,
      ← t2,sq]
    unfold t
    ring
  · intro x hx y hy
    rw [differenceOfBoundedRank_aux_law H _ _ _ _ _ ψ s,eB _ hx _ hy,sub_self]
    intro i hi j hj
    have ee : algebraMap ℂ H.𝔽 (↑ω⁻¹ : ℂ) ^ 2 = s := by
      rw [Units.val_inv_eq_inv_val,map_inv₀,inv_pow,t2,inv_inv]
    rw [Y,S,Matrix.sub_apply,Matrix.mul_diagonal,Matrix.diagonal_mul,
      ite_eq_right (show i ∉ H.A from hi),ite_eq_right (show j ∉ H.A from hj),← ee,sq]
    ring
  intro x hx y hy
  rw [differenceOfBoundedRank_aux_law H _ _ _ _ _ ψ 1,one_mul,tests.1 _ hx _ hy,sub_self]
  intro i hi j hj
  rw [Y,S,Matrix.sub_apply,Matrix.mul_diagonal,Matrix.diagonal_mul,ite_eq_left hi,
    ite_eq_right (show j ∉ H.A from hj),Units.val_inv_eq_inv_val,map_inv₀,mul_comm _ (H.Ψ ψ i j),
    mul_assoc,mul_inv_cancel₀ tn,mul_one,one_mul]

end

section

open Finset
open private Equality.walk_of from GroupOptimization.DeltaModularIP.Shared.Flow.EqualityFence

variable [Fintype V] [Fintype E] [Fintype R] [AddCommGroup G] [Fintype G]
    (H : PortGraph V E R G)

private theorem differenceOfBoundedRank_aux_sep (q : ℕ) (hq : H.PackingAtMost q)
    (L : Set R) (small : (H.diagonalBlock L).rank ≤ 10 * c G + 10) :
    ∃ X : Set V, X.ncard ≤ 10 * c G + 10 + q ∧
      ∀ f ∈ L, ¬ differenceOfBoundedRank_aux_reach H L (H.atVertices X) (.inl (leaf f)) := by
  let t := 10 * c G + 10 + q + 1
  rcases mengerInWalkDigraph H ((mate ∘ leaf) '' L) (leaf '' L) t with paths|⟨Z,size,hit⟩
  · have bound := rankFromDisjointPaths H q hq L (leaf '' L) t paths
    choose g hg eq using fun x : ↥(leaf (E := E) '' L) ↦ x.property
    let u := fun x ↦ (⟨g x,hg x⟩ : L)
    have e : (H.T 1)⁻¹.submatrix (fun f : L ↦ leaf f.val)
        (fun x : ↥(leaf (E := E) '' L) ↦ x.val) =
        (H.diagonalBlock L).submatrix id u := by
      ext i j
      exact congrArg ((H.T 1)⁻¹ (leaf i.val)) (eq j).symm
    rw [e] at bound
    let : Fintype ↥(leaf (E := E) '' L) := Subtype.fintype _
    have le := bound.trans (((H.diagonalBlock L).rank_submatrix_le id u).trans small)
    unfold t at le
    omega
  let v := fun x : Node E R ↦ H.vertex (x.1,false)
  refine ⟨v '' Z,(Set.ncard_image_le (Set.toFinite Z)).trans (Nat.le_of_lt_succ size),?_⟩
  intro f hf h
  obtain ⟨π,⟨a,b,d,y,hy,e⟩,safe⟩ := differenceOfBoundedRank_aux_path H _ _ _ h
  obtain rfl := Set.mem_singleton_iff.mp hy
  obtain ⟨x,hx,m⟩ := hit π ⟨a,b,d,_,⟨f,hf,rfl⟩,e⟩
  exact safe x m ⟨false,by rintro ⟨f,h⟩; exact Bool.noConfusion (congrArg Prod.snd h),⟨x,hx,rfl⟩⟩

omit [Fintype V] [AddCommGroup G] [Fintype G] in
private theorem differenceOfBoundedRank_aux_opposite (L : Set R) (O : Set (Object E R))
    (sep : ∀ f ∈ L, ¬ differenceOfBoundedRank_aux_reach H L O (.inl (leaf f)))
    (v : WalkVertex V E R) (h : differenceOfBoundedRank_aux_reach H L O v) :
    ¬ differenceOfBoundedRank_aux_reach H L O (starVertex v) := by
  induction h with
  | @start x m out =>
    obtain ⟨f,_,rfl⟩ := mem_image.mp m
    simp only [starVertex,walkDigraph_aux_mate]
    exact sep f.val f.property
  | @step x y a e out ih =>
    intro u
    refine ih (u.step (walkDigraph_aux_arc H _ _ e) ?_)
    apply (differenceOfBoundedRank_aux_out O _).mpr
    have r := (differenceOfBoundedRank_aux_out O _).mp a.out
    cases x <;> exact r

private def differenceOfBoundedRank_aux_trim (L : Set R) (O : Set (Object E R)) :
    Set (Object E R) :=
  {o | ∀ b, ¬ differenceOfBoundedRank_aux_reach H L O (.inl (o,b))}

omit [Fintype V] [AddCommGroup G] [Fintype G] in
private theorem differenceOfBoundedRank_aux_sign (L : Set R) (O : Set (Object E R))
    (sep : ∀ f ∈ L, ¬ differenceOfBoundedRank_aux_reach H L O (.inl (leaf f)))
    (x y : Node E R) (t : H.Turn x y) :
    let Rch := differenceOfBoundedRank_aux_reach H L O
    ¬ (Rch (.inl x) ∧ Rch (.inl y)) ∧ ¬ (Rch (.inl (mate x)) ∧ Rch (.inl (mate y))) := by
  let Rch := differenceOfBoundedRank_aux_reach H L O
  let v : WalkVertex V E R := .inr (H.vertex x,-H.sign x)
  have e : starVertex v = .inr (H.vertex y,-H.sign y) := by
    simp [v,starVertex,SignedGraph.mate,t.2.2.1,t.2.2.2]
  have out (z : Node E R) (hz : IsEnd z) (a : Rch (.inl z)) :
      Rch (.inr (H.vertex z,-H.sign z)) :=
    a.step ((walkDigraph_aux_out H _ _).mpr ⟨hz,rfl⟩)
      ((differenceOfBoundedRank_aux_out O _).mpr (by simp [Retained]))
  have inc (z : Node E R) (hz : IsEnd z) (a : Rch (.inl (mate z))) :
      Rch (starVertex (.inr (H.vertex z,-H.sign z))) := by
    cases a with
    | start m _ =>
      obtain ⟨i,_,eq⟩ := mem_image.mp m
      have h := congrArg mate (Sum.inl.inj eq)
      rw [walkDigraph_aux_mate,walkDigraph_aux_mate] at h
      exact (hz ⟨i.val,h⟩).elim
    | step a h _ =>
      obtain ⟨_,rfl⟩ := (walkDigraph_aux_in H _ _).mp h
      simpa only [starVertex,SignedGraph.mate,neg_neg,walkDigraph_aux_mate] using a
  constructor
  · rintro ⟨a,b⟩
    exact differenceOfBoundedRank_aux_opposite H L O sep v (out x t.1 a) (e.symm ▸ out y t.2.1 b)
  rintro ⟨a,b⟩
  apply differenceOfBoundedRank_aux_opposite H L O sep (starVertex v) (inc x t.1 a)
  rw [e]
  exact inc y t.2.1 b

private theorem differenceOfBoundedRank_aux_anti [Fintype I] [DecidableEq I] [Field K]
    (A : Matrix I I K) (C : I → Prop)
    (h : ∀ x y, A x y ≠ 0 → (C x ↔ ¬ C y)) (x y : I) (eq : C x ↔ C y) :
    A⁻¹ x y = 0 := by
  by_cases unit : IsUnit A.det
  · let D := Matrix.diagonal fun x ↦ if C x then (1 : K) else 0
    let B := Matrix.diagonal fun x ↦ if C x then (0 : K) else 1
    have t : D * A = A * B := by
      ext i j
      by_cases a : A i j = 0
      · simp [D,B,a]
      by_cases b : C j <;> simp [D,B,h i j a,b]
    have e : A⁻¹ * D = B * A⁻¹ := by
      calc
        _ = (A⁻¹ * (D * A)) * A⁻¹ := by
          rw [← Matrix.mul_assoc,Matrix.mul_assoc _ A _,Matrix.mul_nonsing_inv A unit,Matrix.mul_one]
        _ = _ := by rw [t,← Matrix.mul_assoc,A.nonsing_inv_mul unit,Matrix.one_mul]
    have z := congrArg (fun M ↦ M x y) e
    by_cases a : C y <;> simp [D,B,eq,a] at z <;> first | exact z.symm | exact z
  rw [Matrix.nonsing_inv_apply_not_isUnit A unit]
  rfl

omit [Fintype V] [Fintype G] in
private theorem differenceOfBoundedRank_aux_zero (L : Set R) (O : Set (Object E R))
    (sep : ∀ f ∈ L, ¬ differenceOfBoundedRank_aux_reach H L O (.inl (leaf f)))
    (χ : AddChar G ℂ) :
    let W := differenceOfBoundedRank_aux_trim H L O
    ∀ i j : {f : R // Sum.inr f ∉ W}, (i.val ∈ L ↔ j.val ∈ L) → H.ΨAfter χ W i j = 0 := by
  intro W i j eq
  let C := fun x : Node E R ↦ differenceOfBoundedRank_aux_reach H L O (.inl x)
  have opp (x : Node E R) (hx : x.1 ∉ W) : C (mate x) ↔ ¬ C x := by
    constructor
    · exact fun a b ↦ differenceOfBoundedRank_aux_opposite H L O sep _ b a
    intro n
    by_contra m
    exact hx (by
      intro b
      rcases x with ⟨o,d⟩
      cases d <;> cases b <;> first | exact n | exact m)
  have link (x y : Remaining W) (h : H.IsLink x.val y.val) : C x.val ↔ ¬ C y.val := by
    rcases h with ⟨_,e⟩|⟨t,_⟩
    · rw [e,opp x.val x.property,not_not]
    have p := differenceOfBoundedRank_aux_sign H L O sep x.val y.val t
    change ¬ (C x.val ∧ C y.val) ∧ ¬ (C (mate x.val) ∧ C (mate y.val)) at p
    rw [opp _ x.property,opp _ y.property] at p
    tauto
  have leafC (f : {f : R // Sum.inr f ∉ W}) : C (leaf f.val) ↔ f.val ∉ L := by
    refine ⟨fun h m ↦ sep _ m h,fun n ↦ ?_⟩
    by_contra no
    have a := (opp (leaf f.val) f.property).mpr no
    cases a with
    | start m _ =>
      obtain ⟨u,_,h⟩ := mem_image.mp m
      exact n ((Sum.inr.inj (congrArg Prod.fst (Sum.inl.inj h)) : u.val = f.val) ▸ u.property)
    | step _ h _ =>
      have a := ((walkDigraph_aux_in H _ _).mp h).1
      rw [walkDigraph_aux_mate] at a
      exact a ⟨_,rfl⟩
  refine differenceOfBoundedRank_aux_anti (H.TAfter χ W) (fun x ↦ C x.val) ?_
    (keptLeaf W i) (keptLeaf W j) ((leafC i).trans ((not_congr eq).trans (leafC j).symm))
  intro x y nz
  by_cases h : H.IsLink x.val y.val
  · exact link x y h
  by_cases g : H.IsLink y.val x.val
  · rw [link y x g,not_not]
  exact (nz (by simp [TAfter,PortGraph.T,h,g])).elim

private def differenceOfBoundedRank_aux_weight (x : Node E R) : ℤ :=
  match x.1 with
  | .inl _ => 0
  | .inr f => if f ∈ H.A then 1 else -1

omit [Fintype V] [Fintype E] [Fintype R] [AddCommGroup G] [Fintype G] in
private theorem differenceOfBoundedRank_aux_total {w : List (Node E R)}
    (hw : H.PortWalk w) {f g : R} (hf : w.head? = some (mate (leaf f)))
    (hg : w.getLast? = some (leaf g)) :
    (w.map (differenceOfBoundedRank_aux_weight H)).sum =
      (if f ∈ H.A then 1 else -1) + (if g ∈ H.A then 1 else -1) := by
  have tail (x : Node E R) (L : List (Node E R)) (hx : IsEnd (mate x))
      (last : (x :: L).getLast? = some (leaf g))
      (ch : (x :: L).IsChain fun a b ↦ H.Turn a (mate b)) :
      ((x :: L).map (differenceOfBoundedRank_aux_weight H)).sum = if g ∈ H.A then 1 else -1 := by
    induction L generalizing x with
    | nil =>
      have e : x = leaf g := Option.some.inj last
      simp [e,differenceOfBoundedRank_aux_weight,leaf]
    | cons y L ih =>
      obtain ⟨t,u⟩ := List.isChain_cons_cons.mp ch
      have zero : differenceOfBoundedRank_aux_weight H x = 0 := by
        rcases x with ⟨o|p,b⟩
        · rfl
        cases b
        · exact (hx ⟨p,rfl⟩).elim
        exact (t.1 ⟨p,rfl⟩).elim
      rw [List.map_cons,List.sum_cons,zero,zero_add]
      exact ih y t.2.1 (by simpa only [List.getLast?_cons_cons] using last) u
  obtain ⟨L,rfl⟩ := List.head?_eq_some_iff.mp hf
  cases L with
  | nil => exact Bool.noConfusion (congrArg Prod.snd (Option.some.inj hg))
  | cons x L =>
    obtain ⟨t,u⟩ := List.isChain_cons_cons.mp hw.2.2
    rw [List.map_cons,List.sum_cons,tail x L t.2.1
      (by simpa only [List.getLast?_cons_cons] using hg) u]
    rfl

omit [Fintype V] [AddCommGroup G] [Fintype G] in
private theorem differenceOfBoundedRank_aux_preserve (L : Set R) (side : L = H.A ∨ L = H.B)
    (X : Set V)
    (sep : ∀ f ∈ L, ¬ differenceOfBoundedRank_aux_reach H L (H.atVertices X) (.inl (leaf f)))
    (Y : Set V) (C : List (List (Node E R))) (h : H.Balanced (H.atVertices (X ∪ Y)) C) :
    H.Balanced (differenceOfBoundedRank_aux_trim H L (H.atVertices X) ∪ H.atVertices Y) C := by
  let wt := differenceOfBoundedRank_aux_weight H
  let k : ℤ := if L = H.A then -1 else 1
  let W := differenceOfBoundedRank_aux_trim H L (H.atVertices X)
  have good (w) (hw : w ∈ C) :
      0 ≤ k * (w.map wt).sum ∧ (k * (w.map wt).sum = 0 → H.Survives (W ∪ H.atVertices Y) w) := by
    obtain ⟨walk,avoid⟩ := h.1 w hw
    have safe : H.Survives (H.atVertices X) w := ⟨walk,by
      rintro x hx ⟨b,e,v⟩
      exact avoid x hx ⟨b,e,Or.inl v⟩⟩
    obtain ⟨⟨f,hf⟩,⟨g,hg⟩,_⟩ := walk
    obtain ⟨u,v⟩ := differenceOfBoundedRank_aux_both H L _ safe hf hg
    have no : ¬ (f ∈ L ∧ g ∈ L) :=
      fun a ↦ sep g a.2 (u a.1 _ (List.mem_of_getLast? hg))
    have calcWeight : 0 ≤ k * (w.map wt).sum ∧ (k * (w.map wt).sum = 0 → f ∈ L ∨ g ∈ L) := by
      unfold wt
      rw [differenceOfBoundedRank_aux_total H safe.1 hf hg]
      unfold k
      split
      · rename_i a
        rw [a] at no ⊢
        split_ifs <;> first | omega | tauto
      · rename_i a
        rw [side.resolve_left a,PortGraph.B] at no ⊢
        simp only [Set.mem_compl_iff] at no ⊢
        split_ifs <;> first | omega | tauto
    refine ⟨calcWeight.1,fun e ↦ ⟨safe.1,fun x hx m ↦ ?_⟩⟩
    rcases m with lost|⟨b,he,hy⟩
    · rcases calcWeight.2 e with p|p
      · exact lost x.2 (u p x hx)
      exact lost (!x.2) (v p x hx)
    exact avoid x hx ⟨b,he,Or.inr hy⟩
  refine ⟨?_,h.2⟩
  have total : k * (C.flatten.map wt).sum = 0 := by
    have e : (C.flatten.map wt).sum = 0 := h.2
    rw [e,mul_zero]
  clear h
  induction C with
  | nil => simp
  | cons w C ih =>
    have rest : 0 ≤ k * (C.flatten.map wt).sum := by
      have all : ∀ D : List (List (Node E R)), D ⊆ w :: C → 0 ≤ k * (D.flatten.map wt).sum := by
        intro D
        induction D with
        | nil => simp
        | cons x D ih =>
          intro sub
          rw [List.flatten_cons,List.map_append,List.sum_append,mul_add]
          exact add_nonneg (good x (sub (by simp))).1 (ih fun _ m ↦ sub (List.mem_cons_of_mem _ m))
      exact all _ (List.subset_cons_of_subset _ (List.Subset.refl _))
    rw [List.flatten_cons,List.map_append,List.sum_append,mul_add] at total
    have h₀ := good w (by simp)
    intro x hx
    rcases List.mem_cons.mp hx with rfl|m
    · exact h₀.2 (by omega)
    exact ih (fun z hz ↦ good z (List.mem_cons_of_mem _ hz)) (by omega) x m

private theorem differenceOfBoundedRank_aux_low (ψ : AddChar G ℂ)
    (YA : Submodule H.𝔽 (H.A → H.𝔽)) (YB : Submodule H.𝔽 (H.B → H.𝔽))
    (hA : finrank H.𝔽 ((H.A → H.𝔽) ⧸ YA) < c G)
    (hB : finrank H.𝔽 ((H.B → H.𝔽) ⧸ YB) < c G) (tests : H.FailedTests ψ YA YB)
    (O : Set (Object E R)) (zero : ∀ χ, ∀ i j : {f : R // Sum.inr f ∉ O},
      (i.val ∈ H.A ↔ j.val ∈ H.A) → H.ΨAfter χ O i j = 0) :
    (H.YAfter ψ 1 O).rank ≤ 4 * c G := by
  let M : Matrix R R H.𝔽 := Matrix.of fun i j ↦
    if (i ∈ H.A ↔ j ∈ H.A) then 0 else H.Y ψ 1 i j
  have sk : Mᵀ = -M := by
    ext i j
    have e : H.Y ψ 1 j i = - H.Y ψ 1 i j := congrArg (fun N ↦ N i j)
      (variationIdentity_aux_skew H ψ 1)
    simp [M,e,iff_comm (a := j ∈ H.A) (b := i ∈ H.A),neg_ite]
  have diag (L : Set R) (side : L = H.A ∨ L = H.B) (x y : L → H.𝔽) :
      H.extend L x ⬝ᵥ M *ᵥ H.extend L y = 0 := by
    have e : M.submatrix (Subtype.val : L → R) (Subtype.val : L → R) = 0 := by
      ext i j
      have hi := i.property
      have hj := j.property
      have same : i.val ∈ H.A ↔ j.val ∈ H.A := by
        rcases side with rfl|rfl
        · exact iff_of_true hi hj
        exact iff_of_false hi hj
      simp [M,same]
    rw [differenceOfBoundedRank_aux_block,e,zero_mulVec,dotProduct_zero]
  refine le_trans (differenceOfBoundedRank_aux_transfer H ψ 1 O M ?_)
    (differenceOfBoundedRank_aux_control H _ _ hA hB M sk
      (fun x _ y _ ↦ diag _ (Or.inl rfl) x y) (fun x _ y _ ↦ diag _ (Or.inr rfl) x y) ?_)
  · intro i j
    by_cases h : i.val ∈ H.A ↔ j.val ∈ H.A
    · right
      exact ⟨ite_eq_left h,by rw [rankStableGraph_aux_entry,zero 1 _ _ h,zero ψ _ _ h,
        mul_zero,zero_mul,sub_zero]⟩
    exact Or.inl (ite_eq_right h)
  intro x hx y hy
  rw [differenceOfBoundedRank_aux_law H _ _ _ _ _ ψ 1,one_mul,tests.1 _ hx _ hy,sub_self]
  intro i hi j hj
  simp [M,Y,S,hi,show j ∉ H.A from hj]

end

/-- Proposition I.14 (A difference of bounded rank). Remove at most 10c + 10 + q vertices X₁
and then only objects to obtain H° = H − O. For every X₂, each balanced collection of port walks
in H − (X₁ ∪ X₂) remains balanced in H° − X₂. A reciprocal rescaling for some nontrivial
character leaves a difference of rank at most 4c on H°. -/
theorem differenceOfBoundedRank [Fintype V] [Fintype E] [Fintype R] [AddCommGroup G] [Fintype G]
    (H : PortGraph V E R G) (q : ℕ) (hq : H.PackingAtMost q) (hG : 2 ≤ Fintype.card G)
    (ρ : G) (hρ : H.Missing ρ) :
    ∃ (X₁ : Set V) (O : Set (Object E R)) (ψ : AddChar G ℂ) (ω : ℂˣ),
      X₁.ncard ≤ 10 * c G + 10 + q ∧ H.atVertices X₁ ⊆ O ∧ ψ ≠ 1 ∧
      (∀ X₂ C, H.Balanced (H.atVertices (X₁ ∪ X₂)) C → H.Balanced (O ∪ H.atVertices X₂) C) ∧
      (H.YAfter ψ ω O).rank ≤ 4 * c G := by
  obtain ⟨ψ,YA,YB,hψ,hA,hB,tests⟩ := failedTest H ρ hρ
  by_cases small : ∃ L, (L = H.A ∨ L = H.B) ∧ (H.diagonalBlock L).rank ≤ 10 * c G + 10
  · obtain ⟨L,side,small⟩ := small
    obtain ⟨X,size,sep⟩ := differenceOfBoundedRank_aux_sep H q hq L small
    let O := differenceOfBoundedRank_aux_trim H L (H.atVertices X)
    refine ⟨X,O,ψ,1,size,?_,hψ,differenceOfBoundedRank_aux_preserve H L side X sep,
      differenceOfBoundedRank_aux_low H ψ YA YB hA hB tests O ?_⟩
    · intro o ho b a
      exact (differenceOfBoundedRank_aux_out (H.atVertices X) _).mp a.out ho
    intro χ i j eq
    apply differenceOfBoundedRank_aux_zero H L _ sep χ i j
    rcases side with rfl|rfl
    · exact eq
    exact not_congr eq
  push Not at small
  obtain ⟨ω,low⟩ := differenceOfBoundedRank_aux_high H q hq hG ρ hρ
    (small _ (Or.inl rfl)) (small _ (Or.inr rfl)) ψ hψ YA YB hA hB tests
  refine ⟨∅,∅,ψ,ω,by simp,?_,hψ,by simp,?_⟩
  · rintro _ ⟨_,_,h⟩
    exact h.elim
  exact (differenceOfBoundedRank_aux_transfer H ψ ω ∅ _ (fun _ _ ↦ Or.inl rfl)).trans low

end GroupOptimization.DeltaModularIP.Cut
end
