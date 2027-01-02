import GroupOptimization.DeltaModularIP.CutTheoremForSignedGraphs.WedgesModuloImageHelpers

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

variable [Field K] [Fintype I]

private theorem wedgesModuloImage_aux_ext {F : Type} [Field F] [Algebra F K]
    (M : Matrix I I F) (a : J → I → F) :
    LinearIndependent F (fun j ↦ bar M (a j)) ↔
      LinearIndependent K (fun j ↦ bar (overField K M) (algebraMap F K ∘ a j)) := by
  let N := overField K M
  let f := algebraMap F K
  let W := Equality.space M
  let Z := Equality.space N
  have mapdot (x y : I → F) : (f ∘ x) ⬝ᵥ (f ∘ y) = f (x ⬝ᵥ y) := by
    simp [dotProduct,map_sum]
  constructor
  · intro h
    apply linearIndependent_iff'.mpr
    intro s g hg i hi
    let A := a '' (Set.univ \ {i})
    have sep : a i ∉ W ⊔ Submodule.span F A := by
      intro m
      obtain ⟨u,hu,v,hv,e⟩ := Submodule.mem_sup.mp m
      have mem : W.mkQ v ∈ Submodule.span F (W.mkQ '' A) := by
        rw [← Submodule.map_span]
        exact ⟨v,hv,rfl⟩
      apply linearIndependent_iff_notMem_span.mp h i
      change W.mkQ (a i) ∈ Submodule.span F ((W.mkQ ∘ a) '' _)
      rw [← e,map_add,show W.mkQ u = 0 from (Submodule.Quotient.mk_eq_zero W).mpr hu,
        zero_add,Set.image_comp]
      exact mem
    obtain ⟨u,kill,ne⟩ := Equality.separates sep
    let l : (I → K) →ₗ[K] K := {
      toFun := fun x ↦ x ⬝ᵥ (f ∘ u)
      map_add' := fun x y ↦ add_dotProduct _ _ _
      map_smul' := fun c x ↦ smul_dotProduct _ _ _ }
    have zero : Z ≤ LinearMap.ker l := by
      apply Equality.space_le
      intro j
      change (f ∘ M.col j) ⬝ᵥ (f ∘ u) = 0
      rw [mapdot,kill _ (Submodule.mem_sup_left (Equality.col_mem M j)),map_zero]
    have eval (j) : Z.liftQ l zero (Z.mkQ (f ∘ a j)) = f (a j ⬝ᵥ u) := mapdot _ _
    change ∑ j ∈ s, g j • Z.mkQ (f ∘ a j) = 0 at hg
    have val := congrArg (Z.liftQ l zero) hg
    rw [map_sum (Z.liftQ l zero),map_zero,Finset.sum_eq_single_of_mem i hi] at val
    · rw [map_smul,smul_eq_mul,eval] at val
      exact (mul_eq_zero.mp val).resolve_right ((map_ne_zero_iff f f.injective).mpr ne)
    · intro j _ hj
      have hz := kill (a j) (Submodule.mem_sup_right
        (Submodule.subset_span (show a j ∈ A from ⟨j,⟨Set.mem_univ _,hj⟩,rfl⟩)))
      rw [map_smul,eval,hz,map_zero,smul_zero]
  · intro h
    apply linearIndependent_iff'.mpr
    intro s g hg i hi
    change ∑ j ∈ s, g j • W.mkQ (a j) = 0 at hg
    simp_rw [← map_smul, ← map_sum] at hg
    obtain ⟨v,hv⟩ := (Submodule.Quotient.mk_eq_zero W).mp hg
    have mem : (∑ j ∈ s, f (g j) • (f ∘ a j)) ∈ Z := by
      refine ⟨f ∘ v,?_⟩
      ext k
      change (f ∘ (fun i ↦ M k i)) ⬝ᵥ (f ∘ v) = _
      rw [mapdot,show (fun i ↦ M k i) ⬝ᵥ v = _ from congrFun hv k]
      simp [Finset.sum_apply,map_sum]
    have eq := (Submodule.Quotient.mk_eq_zero Z).mpr mem
    change Z.mkQ _ = 0 at eq
    simp only [map_sum,map_smul] at eq
    exact (map_eq_zero_iff f f.injective).mp (linearIndependent_iff'.mp h s (f ∘ g) eq i hi)

private theorem wedgesModuloImage_aux_kernel {M : Matrix I I K} (sk : Mᵀ = -M)
    (u) (h : Equality.Kills (Equality.space M) u) : M *ᵥ u = 0 := by
  have e : Mᵀ *ᵥ u = 0 := funext fun i ↦ h _ (Equality.col_mem M i)
  rwa [sk,neg_mulVec,neg_eq_zero] at e

private theorem wedgesModuloImage_aux_eval (x y u v : I → K) :
    u ⬝ᵥ wedge x y *ᵥ v = (x ⬝ᵥ u) * (y ⬝ᵥ v) - (y ⬝ᵥ u) * (x ⬝ᵥ v) := by
  rw [show wedge x y = Equality.wedge x y from rfl,Equality.wedge_action,
    dotProduct_sub,dotProduct_smul,dotProduct_smul,dotProduct_comm u x,dotProduct_comm u y]
  simp [mul_comm]

private theorem wedgesModuloImage_aux_pair (M : Matrix I I K) (sk : Mᵀ = -M) :
    let W := Equality.space M
    let U := LinearMap.ker M.mulVecLin
    ∃ B : ((I → K) ⧸ W) →ₗ[K] ((I → K) ⧸ W) →ₗ[K] (U → U → K),
      ∀ a b (u v : U), B (bar M a) (bar M b) u v = u.val ⬝ᵥ wedge a b *ᵥ v.val := by
  intro W U
  let ev (u : U) : ((I → K) ⧸ W) →ₗ[K] K :=
    W.liftQ { toFun := fun x ↦ x ⬝ᵥ u.val
              map_add' := fun _ _ ↦ add_dotProduct _ _ _
              map_smul' := fun _ _ ↦ smul_dotProduct _ _ _ }
      (fun x hx ↦ variationIdentity_aux_kills sk (u := u.val) u.property x hx)
  refine ⟨LinearMap.mk₂ K (fun a b (u v : U) ↦ ev u a * ev v b - ev u b * ev v a)
    ?_ ?_ ?_ ?_, fun a b u v ↦ (wedgesModuloImage_aux_eval a b u.val v.val).symm⟩
  all_goals intros; funext u v; simp; ring

private theorem wedgesModuloImage_aux_basis (M : Matrix I I K) (sk : Mᵀ = -M)
    (x y a b : I → K) (cong : Congruent M (wedge x y) (wedge a b))
    (ind : LinearIndependent K ![bar M x,bar M y]) :
    ∃ B : Matrix (Fin 2) (Fin 2) K, B.det = 1 ∧ ∀ i : Fin 2,
      ![bar M a,bar M b] i = ∑ j, B j i • ![bar M x,bar M y] j := by
  let W := Equality.space M
  have indep := wedgesModuloImage_aux_ind W x y ind
  have rule : Equality.Rule W 1 x y a b := by
    intro v hv
    rw [one_smul]
    by_contra fail
    obtain ⟨u,hu,ne⟩ := Equality.separates fail
    exact ne ((dotProduct_comm _ _).trans (cong u v (wedgesModuloImage_aux_kernel sk u hu)
      (wedgesModuloImage_aux_kernel sk v hv)))
  have plane := Equality.wedgePlane W 1 x y a b one_ne_zero rule indep
  have coords (z) (hz : z ∈ Equality.plane K a b) :
      ∃ c d : K, bar M z = c • bar M x + d • bar M y ∧
        ∀ u, Equality.Kills W u → z ⬝ᵥ u = c * (x ⬝ᵥ u) + d * (y ⬝ᵥ u) := by
    obtain ⟨w,hw,t,ht,rfl⟩ := Submodule.mem_sup.mp
      (show z ∈ W ⊔ Equality.plane K x y by rw [plane]; exact Submodule.mem_sup_right hz)
    obtain ⟨c,d,rfl⟩ := Equality.plane_mem.mp ht
    refine ⟨c,d,?_,fun u hu ↦ ?_⟩
    · rw [map_add,show bar M w = 0 from (Submodule.Quotient.mk_eq_zero W).mpr hw,
        zero_add,map_add,map_smul,map_smul]
    · rw [add_dotProduct,hu _ hw,zero_add,add_dotProduct,smul_dotProduct,smul_dotProduct]
      rfl
  obtain ⟨p,r,ha,da⟩ := coords a Equality.plane_left
  obtain ⟨q,s,hb,db⟩ := coords b Equality.plane_right
  refine ⟨!![p,q;r,s],?_,?_⟩
  · obtain ⟨u,hu,xu,yu⟩ := indep.dual
    obtain ⟨v,hv,yv,xv⟩ := indep.swap.dual
    have eq := cong u v (wedgesModuloImage_aux_kernel sk u hu) (wedgesModuloImage_aux_kernel sk v hv)
    rw [sub_mulVec,dotProduct_sub,wedgesModuloImage_aux_eval,wedgesModuloImage_aux_eval,
      da u hu,db u hu,da v hv,db v hv,xv,yu] at eq
    rw [Matrix.det_fin_two]
    change p*s - q*r = 1
    apply mul_right_cancel₀ (mul_ne_zero xu yv)
    linear_combination -eq
  · intro i
    fin_cases i <;> simp [Fin.sum_univ_two,ha,hb]

private theorem wedgesModuloImage_aux_dep (M : Matrix I I K) (sk : Mᵀ = -M)
    (x y : I → K) : Congruent M (wedge x y) 0 ↔ Dependent (Equality.space M) x y := by
  let W := Equality.space M
  constructor
  · intro h ind
    have indep := wedgesModuloImage_aux_ind W x y ind
    obtain ⟨u,hu,xu,yu⟩ := indep.dual
    obtain ⟨v,hv,yv,xv⟩ := indep.swap.dual
    have eq := h u v (wedgesModuloImage_aux_kernel sk u hu) (wedgesModuloImage_aux_kernel sk v hv)
    rw [sub_zero,wedgesModuloImage_aux_eval,yu,zero_mul,sub_zero] at eq
    exact mul_ne_zero xu yv eq
  · intro dep u v hu hv
    rw [sub_zero,wedgesModuloImage_aux_eval]
    have ku := variationIdentity_aux_kills sk hu
    have kv := variationIdentity_aux_kills sk hv
    unfold Dependent at dep
    rw [linearIndependent_fin2] at dep
    change ¬ (W.mkQ y ≠ 0 ∧ ∀ c : K, c • W.mkQ y ≠ W.mkQ x) at dep
    by_cases hy : W.mkQ y = 0
    · have mem := (Submodule.Quotient.mk_eq_zero W).mp hy
      simp [ku _ mem,kv _ mem]
    push Not at dep
    obtain ⟨c,hc⟩ := dep hy
    have hm : c • y - x ∈ W := (Submodule.Quotient.mk_eq_zero W).mp
      (show W.mkQ (c • y - x) = 0 by rw [map_sub,map_smul,hc,sub_self])
    have a := ku _ hm
    have b := kv _ hm
    rw [sub_dotProduct,smul_dotProduct,smul_eq_mul,sub_eq_zero] at a b
    rw [← a,← b]
    ring

end

/-- Lemma I.18 (Wedges modulo the image). The wedge restricted to ker Y
descends bilinearly to the quotient by im Y. It vanishes exactly for dependent
pairs, and equal nonzero wedges give bases related by a determinant-one matrix.
Independence modulo the image is unchanged by field extension. As in Section I.7,
this applies after any object deletions from H°. -/
theorem wedgesModuloImage [Fintype V] [Fintype E] [Fintype R] [AddCommGroup G] [Fintype G]
    (H : PortGraph V E R G) (q : ℕ) (hq : H.PackingAtMost q) (hG : 2 ≤ Fintype.card G)
    (ρ : G) (hρ : H.Missing ρ) (ψ : AddChar G ℂ) (hψ : ψ ≠ 1)
    (ω : ℂˣ) (hY : (H.Y ψ ω).rank ≤ 4 * c G)
    (K : Type) [Field K] [Algebra H.𝔽 K] :
    let Y := overField K (H.Y ψ ω)
    let W := LinearMap.range Y.mulVecLin
    let U := LinearMap.ker Y.mulVecLin
    -- (a) The restricted wedge is bilinear in the two classes.
    (∃ B : ((R → K) ⧸ W) →ₗ[K] ((R → K) ⧸ W) →ₗ[K] (U → U → K),
      ∀ a b (u v : U), B (bar Y a) (bar Y b) u v = u.val ⬝ᵥ wedge a b *ᵥ v.val) ∧
    (∀ a₁ a₂, Congruent Y (wedge a₁ a₂) 0 ↔ Dependent W a₁ a₂) ∧
    (∀ a₁ a₂ a₃ a₄, Congruent Y (wedge a₁ a₂) (wedge a₃ a₄) →
      LinearIndependent K ![bar Y a₁, bar Y a₂] →  -- (c) (ā₃, ā₄) = (ā₁, ā₂) B.
      ∃ B : Matrix (Fin 2) (Fin 2) K, B.det = 1 ∧ ∀ i : Fin 2,  -- Column i uses coefficients B j i.
        ![bar Y a₃, bar Y a₄] i = ∑ j, B j i • ![bar Y a₁, bar Y a₂] j) ∧
    (∀ (J : Type) (a : J → R → H.𝔽),
      LinearIndependent H.𝔽 (fun j ↦ bar (H.Y ψ ω) (a j)) ↔
        LinearIndependent K (fun j ↦ bar Y (algebraMap H.𝔽 K ∘ a j))) := by
  intro Y W U
  have sk := variationIdentity_aux_over (K := K) H ψ ω
  exact ⟨wedgesModuloImage_aux_pair Y sk,wedgesModuloImage_aux_dep Y sk,
    wedgesModuloImage_aux_basis Y sk,fun J a ↦ wedgesModuloImage_aux_ext (H.Y ψ ω) a⟩

end GroupOptimization.DeltaModularIP.Cut
end
