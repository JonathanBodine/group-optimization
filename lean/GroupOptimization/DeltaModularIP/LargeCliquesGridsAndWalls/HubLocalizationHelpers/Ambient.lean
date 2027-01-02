import GroupOptimization.DeltaModularIP.BinaryReductionAndRegularity.GraphicReadout
import GroupOptimization.DeltaModularIP.LargeCliquesGridsAndWalls.GainBalancingAtLargeCliqueModelHelpers.Active
import GroupOptimization.DeltaModularIP.ReductionAndCompressionStability.TriangleCells
import GroupOptimization.DeltaModularIP.Shared.Clique.SeamRelation

noncomputable section

namespace GroupOptimization.DeltaModularIP

open Module Function Filter
open scoped Classical
local notation "𝔽₂" => ZMod 2
open Cliques Shared

section

variable {E W : Type} [AddCommGroup W] [Module 𝔽₂ W]

abbrev hubLocalization_aux_ambient (H : Hub E) :=
  ((H.O → 𝔽₂) × Cliques.Bits H.a) × (∀ j, Cliques.Bits (H.dim j))

section

open Shared.Terminal

variable {A : Type} [Fintype A]

omit [Fintype A] in
theorem hubLocalization_aux_twice (x : A → 𝔽₂) : x + x = 0 :=
  funext fun _ ↦ CharTwo.add_self_eq_zero _

private theorem hubLocalization_aux_evenBit {z : A → 𝔽₂} (hz : ZeroOrPair z) :
    z ∈ ev A ∧ (support z).ncard ≤ 2 := by
  rcases hz with rfl | ⟨u,v,rfl⟩
  · simp
  refine ⟨gainBalancingAtLargeCliqueModel_aux_evenPair _ _,?_⟩
  by_cases ne : u = v
  · subst v
    change (support (Relations.pair u u)).ncard ≤ 2
    simp [Relations.self_pair]
  change (support (Relations.pair u v)).ncard ≤ 2
  rw [Relations.support_pair ne,Set.ncard_pair ne]

private theorem hubLocalization_aux_plus (v : A → 𝔽₂) (a : A) :
    (support v).ncard ≤ (support (v + Pi.single a 1)).ncard + 1 := by
  let z : A → 𝔽₂ := Pi.single a 1
  have eq : v + z + z = v := by rw [add_assoc,hubLocalization_aux_twice,add_zero]
  have h := (Set.ncard_le_ncard (support_add (v+z) z)).trans
    (Set.ncard_union_le _ _)
  have size : (support z).ncard = 1 := by simp [z]
  change (support (v+z+z)).ncard ≤ (support (v+z)).ncard + (support z).ncard at h
  rwa [eq,size] at h

private theorem hubLocalization_aux_one {v : A → 𝔽₂} (r : Fin 4 ↪ A)
    (hr : ∀ i, ZeroOrPair (v + Pi.single (r i) 1)) :
    ∃ j, v = Pi.single j 1 := by
  have small (i) := (hubLocalization_aux_evenBit (hr i)).2
  have unit (i : A) : support (Pi.single i 1 : A → 𝔽₂) = {i} := by
    ext j
    simp
  have size : (support v).ncard ≤ 3 := (hubLocalization_aux_plus v (r 0)).trans
    (Nat.add_le_add_right (small 0) _)
  obtain ⟨i,hi⟩ : ∃ i, r i ∉ support v := by
    by_contra! h
    have le := Set.ncard_le_ncard (Set.range_subset_iff.mpr h)
    rw [Set.ncard_range_of_injective r.injective,Nat.card_eq_fintype_card,Fintype.card_fin] at le
    omega
  have dis : Disjoint (support v) (support (Pi.single (r i) 1 : A → 𝔽₂)) := by
    rw [unit,Set.disjoint_singleton_right]
    exact hi
  have h := small i
  rw [gainBalancingAtLargeCliqueModel_aux_union dis,Set.ncard_union_eq dis,unit,Set.ncard_singleton] at h
  have pos : v ≠ 0 := by
    intro zero
    have even := (hubLocalization_aux_evenBit (hr i)).1
    rw [zero,zero_add,ev,evenSpace,LinearMap.mem_ker,LinearMap.sum_apply] at even
    simp at even
  have low : 0 < (support v).ncard := by
    obtain ⟨i,h⟩ := Function.ne_iff.mp pos
    exact (Set.ncard_pos (Set.toFinite _)).mpr ⟨i,h⟩
  obtain ⟨j,hj⟩ := Set.ncard_eq_one.mp (show (support v).ncard = 1 by omega)
  exact ⟨j,Relations.bits_equal (hj.trans (unit j).symm)⟩

-- Four basis points with the same correction suffice for each terminal.
private theorem hubLocalization_aux_terminal (Y : BinarySpace A) (v : A → 𝔽₂)
    (big : 4 * 2 ^ finrank 𝔽₂ Y < Fintype.card A)
    (corr : ∀ i, ∃ w ∈ Y, ∃ p, ZeroOrPair p ∧ v + Pi.single i 1 = w + p) :
    ∃ i, v + Pi.single i 1 ∈ Y := by
  choose w mem z pair val using corr
  let a : A → Y := fun i ↦ ⟨w i,mem i⟩
  obtain ⟨y,r,hy⟩ := geelenGerards_aux_fiber 4 a (by
    rw [Module.card_eq_pow_finrank (K := 𝔽₂),ZMod.card,mul_comm]
    exact big)
  obtain ⟨j,eq⟩ := hubLocalization_aux_one (v := v - y.val) r (fun i ↦ by
    have h : w (r i) = y.val := congrArg Subtype.val (hy i)
    rw [sub_add_eq_add_sub,val,h,add_sub_cancel_left]
    exact pair _)
  exact ⟨j,by rw [← eq,← add_sub_assoc,hubLocalization_aux_twice,zero_sub]; exact Y.neg_mem y.property⟩

end

section

open Shared.Terminal

variable {A : Type} [Fintype A]

abbrev hubLocalization_aux_unit (i : A) : A → 𝔽₂ := Pi.single i 1

def hubLocalization_aux_pairs (x : A → W) := gainBalancingAtLargeCliqueModel_aux_rows (fun e : A × A ↦ x e.1 + x e.2)

theorem hubLocalization_aux_basis (x : A → W) (S : Set A) (ind : LinearIndepOn 𝔽₂ x S)
    :
    ∃ (B : Set A) (p : (B → 𝔽₂) →ₗ[𝔽₂] W) (q : W →ₗ[𝔽₂] (B → 𝔽₂)),
      S ⊆ B ∧ Function.LeftInverse q p ∧ (∀ i, p (hubLocalization_aux_unit i) = x i.val) ∧
      ∀ i, p (q (x i)) = x i := by
  obtain ⟨B,_,sub,span,li⟩ := exists_linearIndepOn_extension ind (Set.subset_univ _)
  let a : B → W := x ∘ Subtype.val
  let p := combination a
  have inj : LinearMap.ker p = ⊥ := by
    apply eq_bot_iff.mpr
    intro z hz
    have h : ∑ i, z i • a i = 0 := by
      simpa only [p,combination,LinearMap.sum_apply,LinearMap.smulRight_apply,LinearMap.proj_apply]
        using LinearMap.mem_ker.mp hz
    exact funext (Fintype.linearIndependent_iff.mp (show LinearIndependent 𝔽₂ a from li) z h)
  let q := p.leftInverse
  have inv : Function.LeftInverse q p := LinearMap.leftInverse_apply_of_inj inj
  refine ⟨B,p,q,sub,inv,combination_single a,?_⟩
  have sub' : Submodule.span 𝔽₂ (x '' B) ≤ LinearMap.range p := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,hi,rfl⟩
    exact ⟨_,combination_single a ⟨i,hi⟩⟩
  intro i
  obtain ⟨y,eq⟩ := sub' (span (show x i ∈ x '' Set.univ from ⟨_,Set.mem_univ _,rfl⟩))
  rw [← eq,inv y]

theorem hubLocalization_aux_affine {B : Set A} (x : A → W)
    (p : (B → 𝔽₂) →ₗ[𝔽₂] W) (q : W →ₗ[𝔽₂] (B → 𝔽₂)) (l : W →ₗ[𝔽₂] 𝔽₂)
    (par : ∀ i, l (x i) = 1) (inv : Function.LeftInverse q p)
    (unit : ∀ i, p (hubLocalization_aux_unit i) = x i.val) (rep : ∀ i, p (q (x i)) = x i)
    {k : ℕ} (low : layers (hubLocalization_aux_pairs x) ≤ k) (big : 4 * 2 ^ f k < Fintype.card B) :
    ∃ (Y : BinarySpace B) (τ : A → B), finrank 𝔽₂ Y ≤ f k ∧ Y ≤ ev B ∧
      (∀ j : B, τ j.val = j) ∧ ∀ i, q (x i) + hubLocalization_aux_unit (τ i) ∈ Y := by
  let _ : DecidableEq B := Classical.typeDecidableEq _
  let _ : Nonempty B := Fintype.card_pos_iff.mp (by omega)
  let u := q ∘ x
  let D (e : A × A) := u e.1 + u e.2
  have fix (j : B) : u j.val = hubLocalization_aux_unit j := by
    unfold u
    rw [comp_apply,← unit,inv _]
  have all (i j : B) (_ : i ≠ j) : ∃ e, D e = Cliques.pair i j :=
    ⟨(i.val,j.val),by simp [D,fix,Cliques.pair,hubLocalization_aux_unit]⟩
  have sum (y : B → 𝔽₂) : ∑ j, y j = l (p y) := by
    have eq : ∑ j, y j • (Pi.single j 1 : B → 𝔽₂) = y := by
      funext j
      simp [Finset.sum_apply,Pi.single_apply]
    conv_rhs => rw [← eq]
    have one (i : B) : p (Pi.single i 1) = x i.val := unit i
    simp [map_sum,one,par]
  have even (e) : D e ∈ ev B := by
    apply LinearMap.mem_ker.mpr
    simp only [LinearMap.sum_apply,LinearMap.proj_apply,sum,D,u,comp_apply,map_add,rep,par,
      CharTwo.add_self_eq_zero]
  have same : gainBalancingAtLargeCliqueModel_aux_rows D = hubLocalization_aux_pairs x := by
    ext z
    rw [gainBalancingAtLargeCliqueModel_aux_mem,hubLocalization_aux_pairs,gainBalancingAtLargeCliqueModel_aux_mem]
    constructor
    · rintro ⟨a,h⟩
      exact ⟨a.comp q,fun i ↦ by rw [h,LinearMap.comp_apply,map_add q]; rfl⟩
    rintro ⟨a,h⟩
    exact ⟨a.comp p,fun i ↦ by rw [h,LinearMap.comp_apply]; simp only [D,u,comp_apply,map_add p,rep]⟩
  obtain ⟨R,dim,corr⟩ := gainBalancingAtLargeCliqueModel_aux_correct D even all (same.symm ▸ low : layers (gainBalancingAtLargeCliqueModel_aux_rows D) ≤ k)
  let Y := R ⊓ ev B
  have size := (Submodule.finrank_mono (show Y ≤ R from inf_le_left)).trans dim
  have correct (i : A) : ∃ j, u i + hubLocalization_aux_unit j ∈ Y := by
    apply hubLocalization_aux_terminal Y (u i)
    · exact (Nat.mul_le_mul_left 4 (Nat.pow_le_pow_right (by decide) size)).trans_lt big
    intro j
    obtain ⟨y,hy,z,hz,h⟩ := corr (i,j.val)
    have mem : y ∈ ev B := by
      have h' := (ev B).sub_mem (even (i,j.val)) (hubLocalization_aux_evenBit hz).1
      rwa [h,add_sub_cancel_right] at h'
    exact ⟨y,⟨hy,mem⟩,z,hz,by simpa only [D,fix] using h⟩
  choose t ht using correct
  refine ⟨Y,fun i ↦ if h : i ∈ B then ⟨i,h⟩ else t i,size,inf_le_right,fun j ↦
    dite_eq_left j.property,?_⟩
  intro i
  change u i + hubLocalization_aux_unit (if h : i ∈ B then (⟨i,h⟩ : B) else t i) ∈ Y
  split
  next h =>
    rw [show u i = hubLocalization_aux_unit (⟨i,h⟩ : B) from fix ⟨i,h⟩,hubLocalization_aux_twice]
    exact Y.zero_mem
  exact ht i

end

def hubLocalization_aux_flag (H : Hub E) (z : hubLocalization_aux_ambient H) : Set (Nodes H.T) :=
  Sum.inl '' support z.1.1 ∪ {v | ∃ j b, H.group j = some b ∧ z.2 j ≠ 0 ∧ v ∈ Sum.inl '' H.T b}

end

section

open Shared.Terminal

variable {E Θ W Z : Type} [Fintype E] [Fintype Θ] [AddCommGroup W] [Module 𝔽₂ W]
  [AddCommGroup Z] [Module 𝔽₂ Z]

/-- A linear change of columns followed by a quotient loses at most
the dimension of the kernel. -/
private theorem largeCliquesForceGraphicFrame_aux_loss [FiniteDimensional 𝔽₂ W] (x : E → W) (A : W →ₗ[𝔽₂] Z) :
    dist (gainBalancingAtLargeCliqueModel_aux_rows x) (gainBalancingAtLargeCliqueModel_aux_rows (A ∘ x)) ≤ finrank 𝔽₂ (LinearMap.ker A) := by
  rw [dist_eq,← Binary.distance_dual,gainBalancingAtLargeCliqueModel_aux_dual,gainBalancingAtLargeCliqueModel_aux_dual]
  let p := combination x
  let q := combination (A ∘ x)
  have eq (v) : q v = A (p v) := by
    simp only [q,p,combination,LinearMap.sum_apply,LinearMap.smulRight_apply,
      comp_apply,map_sum,map_smul]
  have sub : LinearMap.ker p ≤ LinearMap.ker q := by
    intro v hv
    rw [LinearMap.mem_ker,eq,LinearMap.mem_ker.mp hv,map_zero]
  have bound : (LinearMap.ker q).map p ≤ LinearMap.ker A := by
    rintro _ ⟨v,hv,rfl⟩
    rw [LinearMap.mem_ker, ← eq]
    exact hv
  have rank := Binary.finrank_map_add_finrank_inf_ker (LinearMap.ker q) p
  rw [inf_eq_right.mpr sub] at rank
  rw [Binary.distance_of_le sub]
  exact le_trans (Nat.sub_le_iff_le_add.mpr rank.ge) (Submodule.finrank_mono bound)

private theorem largeCliquesForceGraphicFrame_aux_image [FiniteDimensional 𝔽₂ W] (x : E → W) (A : W →ₗ[𝔽₂] Z)
    (K : Submodule 𝔽₂ W) (V : BinarySpace E) (span : K ≤ Submodule.span 𝔽₂ (Set.range x))
    (rep : RepresentsMod x K V) :
    ∃ V' : BinarySpace E, dist V V' ≤ finrank 𝔽₂ (LinearMap.ker A) ∧
      RepresentsMod (A ∘ x) (K.map A) V' := by
  have sub : V ≤ gainBalancingAtLargeCliqueModel_aux_rows x := by
    intro z hz
    obtain ⟨a,_,ha⟩ := (rep z).mp hz
    exact (gainBalancingAtLargeCliqueModel_aux_mem _ _).mpr ⟨a,ha⟩
  refine ⟨gainBalancingAtLargeCliqueModel_aux_rows (A ∘ x) ⊓ V,?_,?_⟩
  · have d := Binary.distance_inf_le (gainBalancingAtLargeCliqueModel_aux_rows x) (gainBalancingAtLargeCliqueModel_aux_rows (A ∘ x)) V
    rw [inf_eq_right.mpr sub] at d
    exact d.trans (largeCliquesForceGraphicFrame_aux_loss x A)
  intro z
  constructor
  · rintro ⟨ha,hz⟩
    obtain ⟨a,eq⟩ := (gainBalancingAtLargeCliqueModel_aux_mem _ _).mp ha
    obtain ⟨b,hb,eb⟩ := (rep z).mp hz
    have agree : Submodule.span 𝔽₂ (Set.range x) ≤ LinearMap.ker (a.comp A - b) := by
      apply Submodule.span_le.mpr
      rintro _ ⟨e,rfl⟩
      exact LinearMap.mem_ker.mpr (sub_eq_zero.mpr ((eq e).symm.trans (eb e)))
    refine ⟨a,?_,eq⟩
    rintro _ ⟨v,hv,rfl⟩
    exact LinearMap.mem_ker.mpr ((sub_eq_zero.mp (LinearMap.mem_ker.mp (agree (span hv)))).trans
      (LinearMap.mem_ker.mp (hb hv)))
  rintro ⟨a,ha,eq⟩
  exact ⟨(gainBalancingAtLargeCliqueModel_aux_mem _ _).mpr ⟨a,eq⟩,
    (rep z).mpr ⟨a.comp A, fun v hv ↦ ha ⟨v,hv,rfl⟩,eq⟩⟩

theorem largeCliquesForceGraphicFrame_aux_zero (F : Frame E Θ) (V : BinarySpace E) (P Q : Set E)
    {k t d m : ℕ} (bal : F.GainBalancing V P Q k t d m) :
    ∃ (Y : Frame E Θ) (R : Set E) (U : BinarySpace E), R ⊆ Q ∧ R.ncard = 3 ∧
      dist V U ≤ f k ∧ Y.ZeroGains U (P ∪ R) (Q \ R) (max t d) m := by
  obtain ⟨Y,R,_,conn,sub,three,g,η,J,hg,⟨K,size,span,pure,rep⟩,modelIn,G₀,φ,cost,zero⟩ := bal
  obtain ⟨T,compl⟩ := G₀.exists_isCompl
  let π := T.projection G₀ compl.symm
  let w : Y.Ambient →ₗ[𝔽₂] Cliques.Bits g :=
    (combination φ).comp (LinearMap.fst _ _ _)
  let A : (Y.Ambient × Cliques.Bits g) →ₗ[𝔽₂] (Y.Ambient × Cliques.Bits g) :=
    (LinearMap.fst _ _ _).prod (π.comp ((LinearMap.snd _ _ _) +
      w.comp (LinearMap.fst _ _ _)))
  have null : LinearMap.ker A ≤ G₀.map (LinearMap.inr 𝔽₂ Y.Ambient (Cliques.Bits g)) := by
    rintro ⟨u,v⟩ h
    change (u,π (v + w u)) = (0,0) at h
    obtain ⟨rfl,hv⟩ := Prod.mk.inj h
    rw [map_zero,add_zero] at hv
    exact ⟨v,(Submodule.projection_apply_eq_zero_iff compl.symm).mp hv,rfl⟩
  have loss := (Submodule.finrank_mono null).trans (Submodule.finrank_map_le _ _)
  let x (e : E) := (Y.F.column e, η e)
  obtain ⟨U,near,hU⟩ := largeCliquesForceGraphicFrame_aux_image x A K V span rep
  let γ (e : E) := π (η e + w (Y.F.column e))
  refine ⟨Y,R,U,sub,three,near.trans (loss.trans cost),conn,g,γ,J,
    hg.trans (le_max_left _ _),⟨K.map A, (Submodule.finrank_map_le _ _).trans
      (size.trans (le_max_left _ _)), ?_, ?_, hU⟩,?_,?_⟩
  · have h := Submodule.map_mono (f := A) span
    rw [Submodule.map_span,← Set.range_comp] at h
    exact h
  · rintro a ⟨⟨u,v⟩,h,eq⟩
    change (u,π (v + w u)) = (0,a) at eq
    obtain ⟨rfl,hv⟩ := Prod.mk.inj eq
    rw [← hv,pure v h,map_zero,add_zero,map_zero]
  · obtain ⟨X,M,hX,block,inside,pin⟩ := modelIn
    exact ⟨X,M,hX.trans (le_max_right _ _),block,inside,pin⟩
  intro S trav
  change ∑ e ∈ S, π (η e + w (Y.F.column e)) = 0
  rw [← map_sum]
  apply (Submodule.projection_apply_eq_zero_iff compl.symm).mpr
  simpa only [w,LinearMap.comp_apply,LinearMap.fst_apply,combination,
    LinearMap.sum_apply,LinearMap.smulRight_apply,LinearMap.proj_apply] using zero S trav

def largeCliquesForceGraphicFrame_aux_bound (k : ℕ) : ℕ :=
  let a := k + 2 * f k
  f k + (f a + f (a + 2 * f a))

open Matrix Shared.Block

def largeCliquesForceGraphicFrame_aux_near (V : BinarySpace E) (Q : Set E) (b c : ℕ) : Prop :=
  ∃ (Y : BinarySpace E) (Θ : Type) (_ : Fintype Θ) (F : Frame E Θ),
    F.F.Represents Y ∧ dist V Y ≤ b ∧ F.FewPerCell Q c

omit [Fintype E] in
private theorem largeCliquesForceGraphicFrame_aux_matrix (S : E → Θ → 𝔽₂) :
    Represents S (spanningCliques_aux_rows (Matrix.of (fun i e ↦ S e i))) := by
  intro y
  rw [spanningCliques_aux_shows]
  constructor
  · rintro ⟨a,ha⟩
    exact ⟨dotProductBilin 𝔽₂ 𝔽₂ a,ha⟩
  rintro ⟨α,hα⟩
  refine ⟨fun i ↦ α (Pi.single i 1), fun e ↦ ?_⟩
  have expand : (∑ i : Θ, S e i • (Pi.single i 1 : Θ → 𝔽₂)) = S e := by
    funext j
    simp [Finset.sum_apply,Pi.single_apply]
  have eq := congrArg α expand
  rw [map_sum] at eq
  rw [hα,dotProduct_comm]
  simpa only [map_smul,smul_eq_mul,dotProduct] using! eq.symm

omit [Fintype E] in
private theorem largeCliquesForceGraphicFrame_aux_spans (V : BinarySpace E) {n : ℕ} (hn : 1 ≤ n)
    (q : Clique.Edge n → E) (full : Clique.CompleteAt V q) :
    ∃ S : E → Fin n → 𝔽₂, SpanningClique V (Set.range q) S := by
  let _ : DecidableEq (Fin n) := Classical.typeDecidableEq _
  obtain ⟨inj,image,total⟩ := full
  have star (i : Fin n) : Clique.difference n (Pi.single i 1) ∈ Replication.copies V q := by
    rw [image]
    exact ⟨_,rfl⟩
  choose row mem readStar using fun i ↦ Replication.mem_copies.mp (star i)
  let S : E → Fin n → 𝔽₂ := fun e i ↦ row i e
  let A : Matrix (Fin n) E 𝔽₂ := Matrix.of row
  have col (e : Clique.Edge n) : S (q e) = Cliques.pair e.val.1 e.val.2 := by
    funext i
    change row i (q e) = _
    have h := congrFun (readStar i) e
    change row i (q e) = (Pi.single i 1 : Fin n → 𝔽₂) e.val.1 - (Pi.single i 1 : Fin n → 𝔽₂) e.val.2 at h
    simp only [h,Cliques.pair,Pi.add_apply,Pi.single_apply,CharTwo.sub_eq_add,eq_comm]
    split_ifs <;> rfl
  have formula (a : Fin n → 𝔽₂) (e : Clique.Edge n) :
      A.vecMulLinear a (q e) = Clique.difference n a e := by
    change a ⬝ᵥ S (q e) = a e.val.1 - a e.val.2
    rw [col,Cliques.pair,dotProduct_add,dotProduct_single,dotProduct_single,mul_one,mul_one,
      CharTwo.sub_eq_add]
  have contained (a) : A.vecMulLinear a ∈ V := by
    rw [vecMulLinear_apply, vecMul_eq_sum]
    exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (mem i)
  have eq : V = spanningCliques_aux_rows A := by
    refine le_antisymm ?_ ?_
    · intro y hy
      have r : y ∘ q ∈ Clique.gradient n := image ▸ (show y ∘ q ∈ Replication.copies V q from ⟨y,hy,rfl⟩)
      obtain ⟨a,ha⟩ := r
      exact ⟨a,sub_eq_zero.mp (total _ (V.sub_mem (contained a) hy) (fun e ↦
        sub_eq_zero.mpr ((formula a e).trans (congrFun ha e))))⟩
    rintro _ ⟨a,rfl⟩
    exact contained a
  have one : (1 : Fin n → 𝔽₂) ∈ LinearMap.ker A.vecMulLinear := by
    apply LinearMap.mem_ker.mpr
    apply total _ (contained _)
    intro e
    rw [formula]
    exact sub_self _
  have ker : LinearMap.ker A.vecMulLinear = 𝔽₂ ∙ (1 : Fin n → 𝔽₂) := by
    refine le_antisymm ?_ ((Submodule.span_singleton_le_iff_mem ..).mpr one)
    intro a ha
    have same (i j : Fin n) (lt : i < j) : a i = a j :=
      sub_eq_zero.mp ((formula a ⟨(i,j),lt⟩).symm.trans (congrFun (LinearMap.mem_ker.mp ha) _))
    let o : Fin n := ⟨0,hn⟩
    refine Submodule.mem_span_singleton.mpr ⟨a o,funext fun i ↦ ?_⟩
    rw [Pi.smul_apply,Pi.one_apply,smul_eq_mul,mul_one]
    exact (show o ≤ i from Nat.zero_le _).eq_or_lt.elim (fun h ↦ congrArg a h) (same o i)
  refine ⟨S,?_,?_,?_,?_,?_,?_⟩
  · rw [eq]
    exact largeCliquesForceGraphicFrame_aux_matrix S
  · let _ : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
    have h := A.vecMulLinear.finrank_range_add_finrank_ker
    rw [ker,finrank_span_singleton one_ne_zero,finrank_pi] at h
    rw [eq,Nat.card_eq_fintype_card]
    exact h
  · intro e
    apply LinearMap.mem_ker.mpr
    rw [LinearMap.sum_apply]
    have h := congrFun (LinearMap.mem_ker.mp one) e
    simpa only [vecMulLinear_apply,vecMul,dotProduct,Pi.one_apply,one_mul,LinearMap.proj_apply] using! h
  · rintro _ ⟨e,rfl⟩
    exact Set.ncard_eq_two.mpr ⟨_,_,e.property.ne,(congrArg support (col e)).trans
      (Relations.support_pair e.property.ne)⟩
  · rintro _ ⟨e,rfl⟩ _ ⟨a,rfl⟩ h
    have same : ({e.val.1,e.val.2} : Set (Fin n)) = {a.val.1,a.val.2} := by
      rw [← Relations.support_pair e.property.ne,← Relations.support_pair a.property.ne]
      exact congrArg support ((col e).symm.trans (h.trans (col a)))
    rcases Set.pair_eq_pair_iff.mp same with ⟨h₁,h₂⟩|⟨h₁,h₂⟩
    · exact congrArg q (Subtype.ext (Prod.ext h₁ h₂))
    exact False.elim (a.property.not_ge (h₁ ▸ h₂ ▸ e.property.le))
  intro x hx
  obtain ⟨i,j,ne,s⟩ := Set.ncard_eq_two.mp hx
  rcases lt_or_gt_of_ne ne with lt|lt
  · let e : Clique.Edge n := ⟨(i,j),lt⟩
    exact ⟨_,Set.mem_range_self e,(col e).trans (Relations.bits_equal
      ((Relations.support_pair ne).trans s.symm))⟩
  let e : Clique.Edge n := ⟨(j,i),lt⟩
  exact ⟨_,Set.mem_range_self e,(col e).trans (Relations.bits_equal
    ((Relations.support_pair ne.symm).trans ((Set.pair_comm j i).trans s.symm)))⟩

private theorem largeCliquesForceGraphicFrame_aux_singletons (S : E → Θ → 𝔽₂) (simple : ∀ e, ZeroOrPair (S e))
    (Q : Set E) (c : ℕ) (hc : 1 ≤ c) :
    ∃ F : Frame E Θ, F.F.Represents (gainBalancingAtLargeCliqueModel_aux_rows S) ∧ F.FewPerCell Q c := by
  have even (e) : ∑ i, S e i = 0 := by
    rcases simple e with h|⟨u,v,h⟩
    · simp [h]
    simp [h,Cliques.pair,Finset.sum_add_distrib,CharTwo.add_self_eq_zero]
  let F : GraphicFrame E Θ E := {
    cell := id
    onto := surjective_id
    dim := fun _ ↦ 0
    column := fun e ↦ (S e,0)
    even := even
    privatePart := fun _ _ _ ↦ rfl }
  have small : F.SmallCells := by
    intro e
    refine ⟨support (S e),?_,?_⟩
    · rcases simple e with h|⟨u,v,h⟩
      · simp [h]
      by_cases he : u = v
      · have eq : S e = 0 := by
          rw [h,he,Cliques.pair]
          funext j
          exact CharTwo.add_self_eq_zero _
        simp [eq]
      rw [h,show support (Cliques.pair u v) = _ from Relations.support_pair he, Set.ncard_pair he]
      decide
    intro T mem _
    by_cases h : e ∈ T
    · rw [show T = {e} from Finset.ext fun i ↦
        ⟨fun hi ↦ Finset.mem_singleton.mpr (mem i hi), fun hi ↦ (Finset.mem_singleton.mp hi).symm ▸ h⟩,
        Finset.sum_singleton]
    rw [show T = ∅ from Finset.eq_empty_iff_forall_notMem.mpr (fun i hi ↦
      h ((show i = e from mem i hi) ▸ hi)),Finset.sum_empty]
    simp
  refine ⟨⟨E,F,small⟩,?_,?_⟩
  · intro x
    rw [gainBalancingAtLargeCliqueModel_aux_mem]
    constructor
    · rintro ⟨a,ha⟩
      exact ⟨a.comp (LinearMap.fst _ _ _),ha⟩
    rintro ⟨a,ha⟩
    exact ⟨a.comp (LinearMap.inl _ _ _),ha⟩
  intro i
  exact (Set.ncard_le_ncard (show {e | e ∈ Q ∧ F.cell e = i} ⊆ {i} from fun _ he ↦ he.2)).trans
    ((Set.ncard_singleton _).trans_le hc)

private theorem largeCliquesForceGraphicFrame_aux_base (V : BinarySpace E) {k n b c : ℕ}
    (low : layers V ≤ k) (hn : 1 ≤ n) (hb : f k ≤ b) (hc : 1 ≤ c)
    (q : Clique.Edge n → E) (full : Clique.CompleteAt V q) :
    largeCliquesForceGraphicFrame_aux_near V (Set.range q) b c := by
  obtain ⟨S,spans⟩ := largeCliquesForceGraphicFrame_aux_spans V hn q full
  obtain ⟨⟨U,size,fix⟩,_⟩ := spanningCliques k E (Fin n) V (Set.range q) S low spans
  have corrected (e : E) : ∃ x, ZeroOrPair x ∧ S e - x ∈ U := by
    by_cases he : e ∈ Set.range q
    · have h : (support (S e)).ncard = 2 := spans.2.2.2.mapsTo he
      obtain ⟨i,j,ne,s⟩ := Set.ncard_eq_two.mp h
      exact ⟨S e,.inr ⟨i,j,Relations.bits_equal (s.trans (Relations.support_pair ne).symm)⟩,
        by rw [sub_self]; exact U.zero_mem⟩
    obtain ⟨u,hu,p,hp,eq⟩ := fix e he
    exact ⟨p,hp,by rw [eq,add_sub_cancel_right]; exact hu⟩
  choose p simple diff using corrected
  obtain ⟨F,rep,few⟩ := largeCliquesForceGraphicFrame_aux_singletons p simple (Set.range q) c hc
  refine ⟨gainBalancingAtLargeCliqueModel_aux_rows p,Fin n,inferInstance,F,rep,?_,few⟩
  let A (s : E → Fin n → 𝔽₂) := Matrix.of fun i e ↦ s e i
  have eq (s : E → Fin n → 𝔽₂) : gainBalancingAtLargeCliqueModel_aux_rows s = spanningCliques_aux_rows (A s) := by
    ext x
    rw [gainBalancingAtLargeCliqueModel_aux_mem,largeCliquesForceGraphicFrame_aux_matrix s x]
  have hv : V = gainBalancingAtLargeCliqueModel_aux_rows S := by
    ext x
    rw [spans.1,gainBalancingAtLargeCliqueModel_aux_mem]
  rw [hv,eq,eq]
  exact (spanningCliques_aux_distance (A S) (A p) U diff).trans (size.trans hb)

theorem noLargeCliquesInCounterexampleSequence_aux_order
    (Y : BinarySpace E) (F : Frame E Θ) (rep : F.F.Represents Y) (c : F.C) :
    Binary.cutOrder (Binary.dual Y) (F.F.cell ⁻¹' {c}) ≤ 2 := by
  obtain ⟨dualKer,cells⟩ := gainBalancingAtLargeCliqueModel_aux_cells Y F rep
  rw [dualKer]
  exact cells.cutOrder_le c

/-- Keep pinned elements as zero columns. A maximal failing set of pins
then gives a counterexample at distance at most one above the target. -/
theorem largeCliquesForceGraphicFrame_aux_threshold (V : BinarySpace E) (Q : Set E) {k n b c : ℕ}
    (low : layers V ≤ k) (hn : 1 ≤ n) (hb : f k ≤ b) (hc : 1 ≤ c)
    (minor : CliqueOn V Q n) (fail : ¬ largeCliquesForceGraphicFrame_aux_near V Q b c) :
    ∃ (U : BinarySpace E) (H : Set E), layers U ≤ k ∧ CliqueAfter U H Q n ∧
      largeCliquesForceGraphicFrame_aux_near U Q (b+1) c ∧ ¬ largeCliquesForceGraphicFrame_aux_near U Q b c := by
  obtain ⟨P,dis,lab,read⟩ := minor
  let q : Clique.Edge n → E := Subtype.val ∘ lab
  have marks : Set.range q = Q := by
    unfold q
    rw [Set.range_comp,lab.surjective.range_eq,Set.image_univ,
      Subtype.range_val]
  have spec : Clique.Specified V q P :=
    ⟨Subtype.val_injective.comp lab.injective,by rw [marks]; exact dis.symm, (gainBalancingAtLargeCliqueModel_aux_reading _ _ _).mpr read⟩
  obtain ⟨H,_,⟨inj,off,clique⟩,total⟩ := Clique.completePins V n q P spec
  have small (T : Set E) : layers (center V T) ≤ k := by
    have h := Readout.copyFlags V T id
    rw [Replication.copies_id] at h
    exact h.trans low
  have base := largeCliquesForceGraphicFrame_aux_base (center V H) (small H) hn hb hc q ⟨inj,clique,total⟩
  rw [marks] at base off
  let family := {T | T ⊆ H ∧ ¬ largeCliquesForceGraphicFrame_aux_near (center V T) Q b c}
  have start : ∅ ∈ family := by
    refine ⟨Set.empty_subset _,?_⟩
    rwa [show center V ∅ = V by ext x; simp [Wing.mem_center_iff]]
  obtain ⟨T,⟨sub,bad⟩,best⟩ := Set.exists_max_image family Set.ncard family.toFinite ⟨_,start⟩
  obtain ⟨i,hi,out⟩ := Set.exists_of_ssubset (show T ⊂ H from ⟨sub,fun h ↦
    bad ((Set.Subset.antisymm sub h).symm ▸ base)⟩)
  have close : largeCliquesForceGraphicFrame_aux_near (center V (insert i T)) Q b c := by
    by_contra no
    exact (Set.ncard_lt_ncard (Set.ssubset_insert out)).not_ge
      (best _ ⟨Set.insert_subset hi sub,no⟩)
  refine ⟨center V T,H,small T,⟨off.symm,lab,(gainBalancingAtLargeCliqueModel_aux_reading _ _ q).mp ?_⟩,?_,bad⟩
  · rwa [← Grid.center_union,Set.union_eq_self_of_subset_left sub]
  obtain ⟨Y,Θ,inst,F,rep,hd,few⟩ := close
  rw [show insert i T = T ∪ {i} by ext; simp,Grid.center_union] at hd
  let U := center V T
  have one : Binary.distance U (center U {i}) ≤ 1 := by
    rw [Binary.distance_comm,Binary.distance_of_le (show center U {i} ≤ U from inf_le_left),
      center,← Binary.finrank_map_add_finrank_inf_ker U (Binary.restrictCoords 𝔽₂ {i}),Nat.add_sub_cancel]
    apply (Submodule.finrank_le _).trans
    simp
  exact ⟨Y,Θ,inst,F,rep,(Binary.distance_triangle U (center U {i}) Y).trans
    ((Nat.add_le_add one hd).trans_eq (Nat.add_comm _ _)),few⟩

theorem largeCliquesForceGraphicFrame_aux_count (V Y : BinarySpace E) (Q : Set E) {n b : ℕ}
    (minor : CliqueOn V Q n) (F : Frame E Θ) (rep : F.F.Represents Y)
    (close : dist V Y ≤ b)
    (outside : ∀ i, Nat.choose (2 * b + 3) 2 < {e | e ∈ Q ∧ F.F.cell e ≠ i}.ncard) :
    F.FewPerCell Q (Nat.choose (2 * b + 3) 2) := by
  have count (A : Set (Clique.Edge n)) (small : Clique.edgeRank A ≤ 2 * b + 2) :
      A.ncard ≤ Nat.choose (2 * b + 3) 2 := by
    apply le_trans _ (Nat.choose_le_choose 2 (Nat.succ_le_succ small))
    -- A basis of vertex stars leaves one unselected vertex per component.
    -- Identify these vertices, recording an edge by its two remaining labels.
    classical
    let row (i : Fin n) (e : A) := Clique.difference n (Pi.single i 1) e.val
    obtain ⟨B,_,_,span,ind⟩ := exists_linearIndepOn_extension
      (linearIndepOn_empty 𝔽₂ row) (Set.subset_univ _)
    have dim : Fintype.card B ≤ Clique.edgeRank A := by
      have li : LinearIndependent 𝔽₂ (row ∘ (Subtype.val : B → Fin n)) := ind
      rw [← finrank_span_eq_card li]
      apply Submodule.finrank_mono
      apply Submodule.span_le.mpr
      rintro _ ⟨i,rfl⟩
      exact ⟨_,⟨Pi.single i.val 1,rfl⟩,rfl⟩
    have extend (x : (A → 𝔽₂) →ₗ[𝔽₂] 𝔽₂) (zero : ∀ i ∈ B, x (row i) = 0)
        (i : Fin n) : x (row i) = 0 := by
      have h : Submodule.span 𝔽₂ (row '' B) ≤ LinearMap.ker x := by
        apply Submodule.span_le.mpr
        rintro _ ⟨j,hj,rfl⟩
        exact LinearMap.mem_ker.mpr (zero j hj)
      exact LinearMap.mem_ker.mp (h (span ⟨i,Set.mem_univ _,rfl⟩))
    let c (i : Fin n) : Option B := if h : i ∈ B then some ⟨i,h⟩ else none
    have label (a : B) (i : Fin n) : some a = c i ↔ i = a.val := by
      unfold c
      split
      · simp [Subtype.ext_iff,eq_comm]
      · constructor
        · simp
        · rename_i off
          rintro rfl
          exact (off a.property).elim
    let ends (e : A) : Finset (Option B) := {c e.val.val.1,c e.val.val.2}
    have sees (e : A) (a : B) : some a ∈ ends e ↔ row a.val e ≠ 0 := by
      simp only [ends,Finset.mem_insert,Finset.mem_singleton,label,row,Clique.EdgeTests.detects]
    have card (e : A) : (ends e).card = 2 := by
      apply Finset.card_pair
      intro eq
      have zero (i : Fin n) (hi : i ∈ B) : row i e = 0 := by
        by_contra nz
        let a : B := ⟨i,hi⟩
        have mem := (sees e a).mpr nz
        simp only [ends,eq,Finset.mem_insert,Finset.mem_singleton,or_self] at mem
        exact e.val.property.ne (((label a _).mp (mem.trans eq.symm)).trans
          ((label a _).mp mem).symm)
      exact (Clique.EdgeTests.detects e.val _).mpr (.inl rfl)
        (extend (LinearMap.proj e) zero e.val.val.1)
    let encode (e : A) : ↥(Finset.univ.powersetCard 2 : Finset (Finset (Option B))) :=
      ⟨ends e,Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,card e⟩⟩
    have inj : Function.Injective encode := by
      intro e d eq
      have h : ends e = ends d := congrArg Subtype.val eq
      have same (i : Fin n) (hi : i ∈ B) : row i e = row i d := by
        apply (show ∀ a b : 𝔽₂, (a ≠ 0 ↔ b ≠ 0) → a = b by decide)
        exact (sees e ⟨i,hi⟩).symm.trans (h.symm ▸ sees d ⟨i,hi⟩)
      have agree (i : Fin n) : row i e = row i d := by
        let coord (a : A) : (A → 𝔽₂) →ₗ[𝔽₂] 𝔽₂ := LinearMap.proj a
        have ext := extend (coord e - coord d)
        simp only [coord,LinearMap.sub_apply,LinearMap.proj_apply,sub_eq_zero] at ext
        exact ext same i
      have both (i : Fin n) : (e.val.val.1 = i ∨ e.val.val.2 = i) ↔
          (d.val.val.1 = i ∨ d.val.val.2 = i) := by
        rw [← Clique.EdgeTests.detects,← Clique.EdgeTests.detects]
        exact not_congr (congrArg (· = 0) (agree i) |>.to_iff)
      have lo := (both _).mp (.inl rfl)
      have hi := (both _).mp (.inr rfl)
      have := e.val.property
      have := d.val.property
      exact Subtype.ext (Subtype.ext (Prod.ext (by omega) (by omega)))
    rw [← Nat.card_coe_set_eq,Nat.card_eq_fintype_card]
    refine (Fintype.card_le_of_injective encode inj).trans ?_
    rw [Fintype.card_coe,Finset.card_powersetCard,Finset.card_univ,Fintype.card_option]
    exact Nat.choose_le_choose 2 (Nat.succ_le_succ dim)
  obtain ⟨P,dis,lab,hq⟩ := minor
  let q : Clique.Edge n → E := Subtype.val ∘ lab
  have marks : Set.range q = Q := by
    unfold q
    rw [Set.range_comp,lab.surjective.range_eq,Set.image_univ,Subtype.range_val]
  have spec : Clique.Specified V q P :=
    ⟨Subtype.val_injective.comp lab.injective,by rw [marks]; exact dis.symm, (gainBalancingAtLargeCliqueModel_aux_reading _ _ _).mpr hq⟩
  intro i
  let S := F.F.cell ⁻¹' {i}
  have order : Binary.cutOrder V S ≤ 2*b+2 := by
    have small : Binary.cutOrder (Binary.dual Y) S ≤ 2 :=
      noLargeCliquesInCounterexampleSequence_aux_order Y F rep i
    rw [Binary.cutOrder_dual] at small
    exact (Binary.cutOrder_le_add_two_mul_distance V Y S).trans
      ((Nat.add_le_add small (Nat.mul_le_mul_left 2 close)).trans_eq (Nat.add_comm _ _))
  have high : 2*b+2 < Clique.edgeRank (q ⁻¹' S)ᶜ := by
    by_contra! le
    have eq : {e | e ∈ Q ∧ F.F.cell e ≠ i} = q '' (q ⁻¹' S)ᶜ := by
      rw [← marks]
      ext e
      constructor
      · rintro ⟨⟨a,rfl⟩,h⟩
        exact ⟨a,h,rfl⟩
      rintro ⟨a,h,rfl⟩
      exact ⟨Set.mem_range_self _,h⟩
    have h := outside i
    rw [eq,Set.ncard_image_of_injective _ spec.1] at h
    exact h.not_ge (count _ le)
  have cut := (Clique.minorOrder V n q P spec S).trans order
  have rank := Binary.cutOrder_add_finrank (Clique.gradient n) (q ⁻¹' S)
  change _ + _ = Clique.edgeRank (q ⁻¹' S) + Clique.edgeRank (q ⁻¹' S)ᶜ at rank
  have small : Clique.edgeRank (q ⁻¹' S) ≤ 2 * b + 2 := by
    rcases Clique.eitherSpans n (q ⁻¹' S) with left | right <;> omega
  have eq : {e | e ∈ Q ∧ F.F.cell e = i} = q '' (q ⁻¹' S) := by
    rw [← marks]
    ext e
    constructor
    · rintro ⟨⟨a, rfl⟩, h⟩
      exact ⟨a, h, rfl⟩
    rintro ⟨a, h, rfl⟩
    exact ⟨Set.mem_range_self _, h⟩
  rw [eq, Set.ncard_image_of_injective _ spec.1]
  exact count _ small

def largeCliquesForceGraphicFrame_aux_visible (H : Hub E) (I : Set (Nodes H.T)) (e : E) (b : H.B) :=
  H.group (H.component e) = some b ∧ 2 ≤ {v ∈ H.T b | Sum.inl v ∉ I}.ncard

def largeCliquesForceGraphicFrame_aux_separated (H : Hub E) (I : Set (Nodes H.T)) (F : Frame E Θ) :=
  ∀ e e' b b', F.F.cell e = F.F.cell e' →
    largeCliquesForceGraphicFrame_aux_visible H I e b → largeCliquesForceGraphicFrame_aux_visible H I e' b' → b = b'

theorem largeCliquesForceGraphicFrame_aux_outside (H : Hub E) (I : Set (Nodes H.T)) (F : Frame E Θ)
    (Q : Set E) {s : ℕ} (many : s + 2 ≤ H.survivors Q I)
    (apart : largeCliquesForceGraphicFrame_aux_separated H I F) (i : F.C) :
    s < {e | e ∈ Q ∧ F.F.cell e ≠ i}.ncard := by
  let D := {e | e ∈ Q ∧ F.F.cell e ≠ i}
  let B := {b | ∃ e, F.F.cell e = i ∧ largeCliquesForceGraphicFrame_aux_visible H I e b}
  have small : B.ncard ≤ 1 := (Set.ncard_le_one B.toFinite).mpr (by
    rintro b ⟨e,h,u⟩ b' ⟨e',h',v⟩
    exact apart _ _ _ _ (h.trans h'.symm) u v)
  let X := {b | 2 ≤ {v ∈ H.T b | Sum.inl v ∉ I}.ncard ∧
    ∃ e ∈ Q, H.group (H.component e) = some b}
  have cover : some '' X ⊆ some '' B ∪ (H.group ∘ H.component) '' D := by
    rintro _ ⟨b,⟨card,e,mem,val⟩,rfl⟩
    by_cases eq : F.F.cell e = i
    · exact .inl ⟨b,⟨e,eq,val,card⟩,rfl⟩
    exact .inr ⟨e,⟨mem,eq⟩,val⟩
  have le := (Set.ncard_le_ncard cover).trans ((Set.ncard_union_le _ _).trans
    (Nat.add_le_add ((Set.ncard_image_le B.toFinite).trans small) (Set.ncard_image_le D.toFinite)))
  rw [Set.ncard_image_of_injective _ (Option.some_injective H.B)] at le
  change s + 2 ≤ X.ncard at many
  change s < D.ncard
  omega

section

open Shared.PairRepair

private def largeCliquesForceGraphicFrame_aux_chart (U : BinarySpace E) (t : (E → 𝔽₂) → W) (J : Set E) :=
  chart U J ∧ ∀ i ∈ J, ∃ x ∈ U, (∀ j ∈ J, x j = if j = i then 1 else 0) ∧ t x = 0

omit [Module 𝔽₂ W] in
private theorem largeCliquesForceGraphicFrame_aux_pivot (U : BinarySpace E) (t : (E → 𝔽₂) → W)
    (triple : ∀ a b, Elementary U a → Elementary U b → Elementary U (a+b) →
      t (a+b) = t a + t b) {J : Set E} (hj : largeCliquesForceGraphicFrame_aux_chart U t J)
    (i : E) (hi : i ∈ J) (x : E → 𝔽₂) (hx : x ∈ U)
    (one : ∀ j ∈ J, x j = if j = i then 1 else 0) (tx : t x = 0)
    (a : E) (ha : a ∉ J) (hit : x a = 1) : largeCliquesForceGraphicFrame_aux_chart U t (insert a (J \ {i})) := by
  let L := insert a (J \ {i})
  have free : onto U L := by
    intro y
    obtain ⟨z,mem,eq⟩ := hj.1.2 y
    refine ⟨z + (y a - z a) • x,U.add_mem mem (U.smul_mem _ hx),?_⟩
    rintro j (rfl | ⟨h,ne⟩)
    · simp [hit]
    rw [Pi.add_apply,Pi.smul_apply,one _ h,ite_eq_right (show j ≠ i from ne),smul_zero,
      add_zero,eq _ h]
  have basis : chart U L := by
    refine ⟨(rankRules U L).1.mpr ?_,free⟩
    rw [(rankRules U L).2.1.mp free,← (rankRules U J).1.mp hj.1.1,(rankRules U J).2.1.mp hj.1.2]
    have eq : J = insert i (J \ {i}) := by ext j; simp; grind
    unfold L
    rw [Set.ncard_insert_of_notMem (show a ∉ J \ {i} from fun h ↦ ha h.1)]
    exact (Set.ncard_insert_of_notMem (show i ∉ J \ {i} by simp)).symm.trans
      (congrArg Set.ncard eq.symm)
  refine ⟨basis,?_⟩
  rintro j (rfl|⟨hj',diff⟩)
  · refine ⟨x,hx,?_,tx⟩
    rintro u (rfl|⟨hu,ne⟩)
    · simp [hit]
    rw [one _ hu,ite_eq_right (show u ≠ i from ne),ite_eq_right (show u ≠ j from
      fun e ↦ ha (e ▸ hu))]
  obtain ⟨y,hy,row,ty⟩ := hj.2 _ hj'
  by_cases zero : y a = 0
  · refine ⟨y,hy,?_,ty⟩
    rintro u (rfl|⟨hu,_⟩)
    · rw [zero,ite_eq_right (show u ≠ j from fun e ↦ ha (e ▸ hj'))]
    exact row _ hu
  have val (u) (hu : u ∈ L) : (y+x) u = if u = j then 1 else 0 := by
    rcases hu with rfl|⟨h,ne⟩
    · rw [Pi.add_apply,hit,Relations.nz_one zero,CharTwo.add_self_eq_zero,
        ite_eq_right (show u ≠ j from fun e ↦ ha (e ▸ hj'))]
    rw [Pi.add_apply,one _ h,ite_eq_right (show u ≠ i from ne),add_zero,row _ h]
  have mem := U.add_mem hy hx
  refine ⟨_,mem,val,?_⟩
  rw [triple _ _ (unitElementary U J hj.1 j hj' _ hy row)
    (unitElementary U J hj.1 i hi _ hx one)
    (unitElementary U L basis j (.inr ⟨hj',diff⟩) _ mem val),ty,tx,add_zero]

-- Pivoting a slot of the target word to an unused position strictly
-- decreases the number of nonzero slots of the word.
omit [Module 𝔽₂ W] in
private theorem largeCliquesForceGraphicFrame_aux_propagate (U : BinarySpace E) (t : (E → 𝔽₂) → W)
    (triple : ∀ a b, Elementary U a → Elementary U b → Elementary U (a+b) →
      t (a+b) = t a + t b) {B : Set E} (basis : largeCliquesForceGraphicFrame_aux_chart U t B)
    (w : E → 𝔽₂) (hw : Elementary U w) : t w = 0 := by
  let good := {J | largeCliquesForceGraphicFrame_aux_chart U t J}
  obtain ⟨J,hj,best⟩ := Set.exists_min_image good (fun J ↦ (support w ∩ J).ncard)
    good.toFinite ⟨B,basis⟩
  change largeCliquesForceGraphicFrame_aux_chart U t J at hj
  obtain ⟨i,hi,hit⟩ : ∃ i ∈ J, w i ≠ 0 := by
    by_contra! no
    exact hw.2.1 (hj.1.1 w hw.1 no)
  obtain ⟨x,hx,one,tx⟩ := hj.2 i hi
  have sub : support x ⊆ support w := by
    intro a ha
    by_contra miss
    have out : a ∉ J := by
      intro h
      have eq : a = i := by_contra fun ne ↦ ha ((one _ h).trans (ite_eq_right ne))
      exact miss (eq.symm ▸ hit)
    have step := largeCliquesForceGraphicFrame_aux_pivot U t triple hj i hi x hx one tx a out (Relations.nz_one ha)
    have lt : support w ∩ insert a (J \ {i}) ⊂ support w ∩ J := by
      refine ⟨?_,fun h ↦ ?_⟩
      · rintro j ⟨h,rfl|⟨j',_⟩⟩
        · exact (miss h).elim
        exact ⟨h,j'⟩
      exact (h (show i ∈ support w ∩ J from ⟨hit,hi⟩)).2.elim
        (fun e ↦ out (e ▸ hi)) (fun p ↦ p.2 rfl)
    exact (Set.ncard_lt_ncard lt).not_ge (best _ step)
  have nx := (unitElementary U J hj.1 i hi _ hx one).2.1
  rwa [Relations.bits_equal (Set.Subset.antisymm (hw.2.2 x hx nx sub) sub)]

end

private theorem largeCliquesForceGraphicFrame_aux_extend (U : BinarySpace E) (b : (E → 𝔽₂) → W)
    (triple : ∀ y z, Elementary U y → Elementary U z → Elementary U (y+z) →
      b (y+z) = b y + b z) :
    ∃ t : (E → 𝔽₂) →ₗ[𝔽₂] W, ∀ w, Elementary U w → t w = b w := by
  obtain ⟨J,_,basis,_⟩ := PairRepair.chartOn U Set.univ
    (fun z _ h ↦ funext fun i ↦ h i (Set.mem_univ _))
  choose r mem row using fun i : J ↦
    (PairRepair.onUnits U J).mp basis.2 i.val i.property
  let t := (combination (b ∘ r)).comp (read 𝔽₂ (Subtype.val : J → E))
  let f (z) := t z - b z
  have rule (y z) (hy : Elementary U y) (hz : Elementary U z) (hs : Elementary U (y+z)) :
      f (y+z) = f y + f z := by
    unfold f
    rw [map_add,triple _ _ hy hz hs]
    abel
  have good : largeCliquesForceGraphicFrame_aux_chart U f J := by
    refine ⟨basis,fun j hj ↦ ?_⟩
    let i : J := ⟨j,hj⟩
    have eq : read 𝔽₂ (Subtype.val : J → E) (r i) = hubLocalization_aux_unit i := by
      funext k
      change r i k.val = _
      rw [row _ _ k.property]
      simp [hubLocalization_aux_unit,Pi.single_apply,Subtype.ext_iff]
    refine ⟨r i,mem i,row i,sub_eq_zero.mpr ?_⟩
    unfold t
    rw [LinearMap.comp_apply,eq]
    exact combination_single _ _
  exact ⟨t,fun w hw ↦ sub_eq_zero.mp (largeCliquesForceGraphicFrame_aux_propagate U f rule good w hw)⟩

private theorem largeCliquesForceGraphicFrame_aux_light (Y : BinarySpace Θ) :
    ∃ D : Set Θ, D.ncard ≤ 6 * finrank 𝔽₂ Y ∧
      ∀ y ∈ Y, (support y).ncard ≤ 6 → support y ⊆ D := by
  let S := {y | y ∈ Y ∧ (support y).ncard ≤ 6}
  obtain ⟨B,sub,_,cover,ind⟩ := exists_linearIndepOn_extension
    (linearIndepOn_empty 𝔽₂ (id : (Θ → 𝔽₂) → Θ → 𝔽₂)) (Set.empty_subset S)
  let D := ⋃ y : B, support y.val
  have dim : Fintype.card B ≤ finrank 𝔽₂ Y := by
    have li : LinearIndependent 𝔽₂ (Subtype.val : B → Θ → 𝔽₂) := ind
    rw [← finrank_span_eq_card li]
    exact Submodule.finrank_mono (Submodule.span_le.mpr (by
      rintro _ ⟨y,rfl⟩
      exact (sub y.property).1))
  refine ⟨D,?_,?_⟩
  · refine (Set.ncard_iUnion_le_of_fintype (fun y : B ↦ support y.val)).trans ?_
    calc
      _ ≤ ∑ _ : B, 6 := Finset.sum_le_sum fun y _ ↦ (sub y.property).2
      _ = 6 * Fintype.card B := by simp [Nat.mul_comm]
      _ ≤ _ := Nat.mul_le_mul_left _ dim
  have incl : Submodule.span 𝔽₂ (id '' B) ≤ only D := by
    apply Submodule.span_le.mpr
    rintro _ ⟨y,hy,rfl⟩
    exact mem_only.mpr (Set.subset_iUnion (fun y : B ↦ support y.val) ⟨y,hy⟩)
  exact fun y hy small ↦ mem_only.mp (incl (cover ⟨y,⟨hy,small⟩,rfl⟩))

private theorem largeCliquesForceGraphicFrame_aux_collapse [Nonempty Θ] (Y : BinarySpace Θ) (even : Y ≤ ev Θ) :
    ∃ π : (Θ → 𝔽₂) →ₗ[𝔽₂] (Θ → 𝔽₂),
      (∀ y ∈ Y, (support y).ncard ≤ 6 → π y = 0) ∧
      (∀ z, ZeroOrPair z → ZeroOrPair (π z)) ∧
      finrank 𝔽₂ (LinearMap.range (π - LinearMap.id)) ≤ 6 * finrank 𝔽₂ Y := by
  obtain ⟨D,dim,sub⟩ := largeCliquesForceGraphicFrame_aux_light Y
  let o := Classical.arbitrary Θ
  let r (u : Θ) := if u ∈ D then o else u
  let π := combination (fun i ↦ hubLocalization_aux_unit (r i))
  have single (i) : π (Pi.single i 1) = hubLocalization_aux_unit (r i) := combination_single _ _
  refine ⟨π,?_,?_,?_⟩
  · intro y hy small
    have zero : ∑ i, y i = 0 := by
      simpa only [LinearMap.sum_apply,LinearMap.proj_apply] using LinearMap.mem_ker.mp (even hy)
    unfold π
    simp only [combination,LinearMap.sum_apply,LinearMap.smulRight_apply,LinearMap.proj_apply]
    rw [show (0 : Θ → 𝔽₂) = ∑ i, y i • hubLocalization_aux_unit o by rw [← Finset.sum_smul,zero,zero_smul]]
    apply Finset.sum_congr rfl
    intro i _
    by_cases h : y i = 0
    · rw [h,zero_smul,zero_smul]
    rw [show r i = o from ite_eq_left (sub y hy small h)]
  · rintro _ (rfl | ⟨u,v,rfl⟩)
    · exact .inl (map_zero _)
    exact .inr ⟨r u,r v,by rw [Cliques.pair,map_add,single,single]; rfl⟩
  let l := π - LinearMap.id
  let a (i : D) := l (Pi.single i.val 1)
  have ran : l.range ≤ Submodule.span 𝔽₂ (Set.range a) := by
    rintro _ ⟨y,rfl⟩
    have eq : ∑ i, y i • (Pi.single i 1 : Θ → 𝔽₂) = y := by
      funext j
      simp [Finset.sum_apply,Pi.single_apply]
    rw [← eq,map_sum]
    apply Submodule.sum_mem
    intro i _
    rw [map_smul]
    apply Submodule.smul_mem
    by_cases h : i ∈ D
    · exact Submodule.subset_span ⟨⟨i,h⟩,rfl⟩
    have hi : r i = i := ite_eq_right h
    unfold l
    rw [LinearMap.sub_apply,LinearMap.id_apply,single,hi,hubLocalization_aux_unit,sub_self]
    exact Submodule.zero_mem _
  refine (Submodule.finrank_mono ran).trans ((finrank_range_le_card (R := 𝔽₂) a).trans ?_)
  rwa [← Nat.card_eq_fintype_card,Nat.card_coe_set_eq]

-- The same error space works simultaneously for all exterior components.
private theorem largeCliquesForceGraphicFrame_aux_exterior [Nonempty Θ] (Y : BinarySpace Θ) (even : Y ≤ ev Θ) :
    ∃ R : BinarySpace Θ, finrank 𝔽₂ R ≤ 7 * finrank 𝔽₂ Y ∧
      ∀ {I : Type} [Fintype I] (T : BinarySpace I) (q : (I → 𝔽₂) →ₗ[𝔽₂] (Θ → 𝔽₂)),
        (∀ w, Elementary T w → ∃ z, ZeroOrPair z ∧ z - q w ∈ Y) →
        ∃ t : (I → 𝔽₂) →ₗ[𝔽₂] (Θ → 𝔽₂), Pair.Mapping T t ∧ T.map (t - q) ≤ R := by
  obtain ⟨π,kill,pairs,dim⟩ := largeCliquesForceGraphicFrame_aux_collapse Y even
  let R := Y ⊔ LinearMap.range (π - LinearMap.id)
  refine ⟨R,?_,?_⟩
  · have rank := Submodule.finrank_sup_add_finrank_inf_eq Y (LinearMap.range (π - LinearMap.id))
    unfold R
    omega
  intro I inst T q near
  have chooseAll (w) : ∃ z, Elementary T w → ZeroOrPair z ∧ z - q w ∈ Y := by
    by_cases hw : Elementary T w
    · obtain ⟨z,h⟩ := near w hw
      exact ⟨z,fun _ ↦ h⟩
    exact ⟨0,fun h ↦ (hw h).elim⟩
  choose z value using chooseAll
  have triple (x y) (hx : Elementary T x) (hy : Elementary T y) (hs : Elementary T (x+y)) :
      π (z (x+y)) = π (z x) + π (z y) := by
    have mem : z (x+y) - (z x + z y) ∈ Y := by
      have h := Y.sub_mem (value _ hs).2 (Y.add_mem (value _ hx).2 (value _ hy).2)
      rw [map_add] at h
      convert h using 1
      abel
    have bound (w) (hw : Elementary T w) := (hubLocalization_aux_evenBit (value w hw).1).2
    have size : (support (z (x+y) - (z x + z y))).ncard ≤ 6 := by
      have s (a b : Θ → 𝔽₂) : (support (a+b)).ncard ≤ (support a).ncard + (support b).ncard :=
        (Set.ncard_le_ncard (support_add a b)).trans (Set.ncard_union_le _ _)
      rw [sub_eq_add_neg,show -(z x + z y) = z x + z y from neg_eq_of_add_eq_zero_left (hubLocalization_aux_twice _)]
      exact (s _ _).trans (Nat.add_le_add (bound _ hs) ((s _ _).trans
        (Nat.add_le_add (bound _ hx) (bound _ hy))))
    have h := kill _ mem size
    rwa [map_sub,map_add,sub_eq_zero] at h
  obtain ⟨t,agree⟩ := largeCliquesForceGraphicFrame_aux_extend T (π ∘ z) triple
  have pair (w) (hw : Elementary T w) : ZeroOrPair (t w) := by
    rw [agree w hw]
    exact pairs _ (value w hw).1
  have spans : Submodule.span 𝔽₂ {w | Elementary T w} = T :=
    le_antisymm (Submodule.span_le.mpr fun _ h ↦ h.1) (Relations.span_elementary T)
  refine ⟨t,⟨?_,?_⟩,?_⟩
  · have incl : T ≤ (ev Θ).comap t := by
      rw [← spans]
      exact Submodule.span_le.mpr fun w hw ↦ (hubLocalization_aux_evenBit (pair w hw)).1
    intro w hw
    simpa only [LinearMap.sum_apply,LinearMap.proj_apply] using LinearMap.mem_ker.mp (incl hw)
  · intro w hw
    rw [Nat.card_coe_set_eq]
    exact (hubLocalization_aux_evenBit (pair _ hw)).2
  rw [← spans,Submodule.map_le_iff_le_comap]
  apply Submodule.span_le.mpr
  intro w hw
  refine Submodule.mem_comap.mpr (Submodule.mem_sup.mpr
    ⟨_,(value _ hw).2,_,⟨z w,rfl⟩,?_⟩)
  rw [LinearMap.sub_apply,LinearMap.id_apply,LinearMap.sub_apply,agree _ hw,Function.comp_apply]
  abel

section

variable {C : Type}

private theorem largeCliquesForceGraphicFrame_aux_independent (T : BinarySpace E) (p : E → C)
    (ind : Clique.Independent T p) (m : (E → 𝔽₂) →ₗ[𝔽₂] W) (B : Submodule 𝔽₂ W)
    (detect : ∀ v, m v ∈ B ↔ v ∈ T) :
    iSupIndep fun i ↦ (Submodule.span 𝔽₂ ((fun e ↦ m (hubLocalization_aux_unit e)) '' Reduction.block p i)).map B.mkQ := by
  apply (iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero _).mpr
  intro s y hy zero i hi
  have existsWord (j) (hj : j ∈ s) : ∃ x : E → 𝔽₂,
      support x ⊆ Reduction.block p j ∧ B.mkQ (m x) = y j := by
    obtain ⟨v,hv,ev⟩ := hy j hj
    rw [show Submodule.span 𝔽₂ ((fun e ↦ m (hubLocalization_aux_unit e)) '' Reduction.block p j) =
      (only (Reduction.block p j)).map m from lin_columns m _] at hv
    obtain ⟨x,hx,rfl⟩ := hv
    exact ⟨x,mem_only.mp hx,ev⟩
  choose! x sub val using existsWord
  have sum : ∑ j ∈ s, x j ∈ T := by
    rw [← detect,← Submodule.Quotient.mk_eq_zero B]
    change B.mkQ (m _) = 0
    rw [map_sum,map_sum]
    exact (Finset.sum_congr rfl val).trans zero
  have cut : (p ⁻¹' {i}).indicator (∑ j ∈ s, x j) = x i := by
    funext e
    by_cases h : p e = i
    · rw [Set.indicator_of_mem (show e ∈ p ⁻¹' {i} from h),Finset.sum_apply,Finset.sum_eq_single_of_mem i hi]
      intro j hj ne
      exact notMem_support.mp (fun he ↦ ne ((show p e = j from sub j hj he).symm.trans h))
    rw [Set.indicator_of_notMem (show e ∉ p ⁻¹' {i} from h)]
    exact (notMem_support.mp (fun he ↦ h (sub i hi he))).symm
  have h := ind {i} _ sum
  rw [cut] at h
  rw [← val i hi,Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero,detect]
  exact h

private theorem largeCliquesForceGraphicFrame_aux_generated (T : BinarySpace E) (p : E → C)
    (f : (E → 𝔽₂) →ₗ[𝔽₂] (Θ → 𝔽₂)) (pairs : Pair.Mapping T f)
    (m : (E → 𝔽₂) →ₗ[𝔽₂] W) (ι : ev Θ →ₗ[𝔽₂] W)
    (detect : ∀ v, m v ∈ LinearMap.range ι ↔ v ∈ T)
    (read : ∀ v ∈ T, ∃ u : ev Θ, u.val = f v ∧ ι u = m v) :
    Reduction.PairGenerated (fun e ↦ m (hubLocalization_aux_unit e)) p ι := by
  intro c S _
  let L := (only S).map m ⊓ LinearMap.range ι
  rw [show Submodule.span 𝔽₂ ((fun e ↦ m (hubLocalization_aux_unit e)) '' S) = (only S).map m from lin_columns m S]
  let P := Submodule.span 𝔽₂ {y | y ∈ L ∧ ∃ u : ev Θ, (support u.val).ncard = 2 ∧ ι u = y}
  change L = P
  refine le_antisymm ?_ (Submodule.span_le.mpr fun _ h ↦ h.1)
  have all : Pair.onSet T S ≤ P.comap m := by
    refine (Relations.span_elementary _).trans (Submodule.span_le.mpr ?_)
    intro v hv
    have elem := Pair.elementary_of_onSet (show Pair.Elementary (Pair.onSet T S) v from hv)
    obtain ⟨u,eq,hu⟩ := read v elem.1
    change m v ∈ P
    rw [← hu]
    by_cases zero : u.val = 0
    · rw [show u = 0 from Subtype.ext zero,map_zero]
      exact P.zero_mem
    have size : (support u.val).ncard ≤ 2 := by
      rw [eq,← Nat.card_coe_set_eq]
      exact pairs.2 _ elem
    have even := (gainBalancingAtLargeCliqueModel_aux_even.mp
      (show u.val ∈ GraphicFrames.evenOn Set.univ from ⟨u.property,
        LinearMap.mem_ker.mpr (funext fun j ↦ (j.property (Set.mem_univ _)).elim)⟩)).2
    obtain ⟨j,hj⟩ := Function.ne_iff.mp zero
    have pos := (Set.ncard_pos (Set.toFinite _)).mpr (show (support u.val).Nonempty from ⟨j,hj⟩)
    obtain ⟨a,ha⟩ := even
    refine Submodule.subset_span ⟨⟨⟨v,mem_only.mpr (Pair.mem_onSet.mp hv.1).2,hu.symm⟩,u,rfl⟩,u,by omega,rfl⟩
  rintro _ ⟨⟨x,hx,rfl⟩,mem⟩
  exact all (Pair.mem_onSet.mpr ⟨(detect _).mp mem,mem_only.mp hx⟩)

end

-- Appendix C.8, Step 5. Adjoin a private quotient for the physical
-- relations and refine the parents using Lemma B.14.
private theorem largeCliquesForceGraphicFrame_aux_assemble {C : Type} [Fintype C] (p : E → C)
    (T : BinarySpace E) (f : (E → 𝔽₂) →ₗ[𝔽₂] (Θ → 𝔽₂))
    (large : 4 ≤ Nat.card Θ) (ind : Clique.Independent T p) (pairs : Pair.Mapping T f) :
    ∃ (U : Type) (_ : Fintype U) (F : Frame E U),
      F.F.Represents (Binary.dual (T ⊓ LinearMap.ker f)) ∧
      ∀ e e', F.F.cell e = F.F.cell e' → p e = p e' := by
  let m := f.prod T.mkQ
  let ι := (ev Θ).subtype.prod (0 : ev Θ →ₗ[𝔽₂] ((E → 𝔽₂) ⧸ T))
  let x (e : E) := m (hubLocalization_aux_unit e)
  have inj : Injective ι := fun _ _ eq ↦ Subtype.ext (congrArg Prod.fst eq)
  have visible (v) (hv : v ∈ T) : ∃ u : ev Θ, u.val = f v ∧ ι u = m v := by
    have mem : f v ∈ ev Θ := LinearMap.mem_ker.mpr (by
      simp only [LinearMap.sum_apply,LinearMap.proj_apply,pairs.1 v hv])
    refine ⟨⟨_,mem⟩,rfl,Prod.ext rfl ?_⟩
    exact ((Submodule.Quotient.mk_eq_zero T).mpr hv).symm
  have detect (v) : m v ∈ LinearMap.range ι ↔ v ∈ T := by
    constructor
    · rintro ⟨u,eq⟩
      exact (Submodule.Quotient.mk_eq_zero T).mp (congrArg Prod.snd eq.symm)
    intro hv
    obtain ⟨u,_,eq⟩ := visible v hv
    exact ⟨u,eq⟩
  obtain ⟨U,I,instU,instI,_,G,refines,⟨Υ,faithful,_,columns⟩,small⟩ :=
    Reduction.triangleCells x p ι inj large (largeCliquesForceGraphicFrame_aux_independent T p ind m _ detect)
      (largeCliquesForceGraphicFrame_aux_generated T p f pairs m ι detect visible)
  refine ⟨U,instU,⟨I,G,small⟩,?_,refines⟩
  have eval (v) : combination G.column v = Υ (m v) := by
    have eq : ∑ i, v i • hubLocalization_aux_unit i = v := by
      funext j
      simp [hubLocalization_aux_unit,Finset.sum_apply,Pi.single_apply]
    conv_rhs => rw [← eq]
    simp only [combination,LinearMap.sum_apply,LinearMap.smulRight_apply,LinearMap.proj_apply,
      map_sum,map_smul,← columns,x]
  have same : LinearMap.ker (combination G.column) = T ⊓ LinearMap.ker f := by
    ext v
    rw [LinearMap.mem_ker,eval,Submodule.mem_inf,LinearMap.mem_ker]
    constructor
    · intro hz
      have mem : m v ∈ Reduction.publicAndColumns x ι := by
        apply Submodule.mem_sup_right
        rw [← Set.image_univ]
        change m v ∈ lin ((fun i ↦ m (hubLocalization_aux_unit i)) '' Set.univ)
        rw [lin_columns]
        exact ⟨v,mem_only.mpr (Set.subset_univ _),rfl⟩
      have zero : m v = 0 := faithful mem (Submodule.zero_mem _) (hz.trans (map_zero _).symm)
      exact ⟨(detect v).mp (by rw [zero]; exact Submodule.zero_mem _),congrArg Prod.fst zero⟩
    rintro ⟨hv,zero⟩
    have eq : m v = 0 := Prod.ext zero ((Submodule.Quotient.mk_eq_zero T).mpr hv)
    rw [eq,map_zero]
  rw [← same,← gainBalancingAtLargeCliqueModel_aux_dual,Binary.dual_dual]
  exact gainBalancingAtLargeCliqueModel_aux_mem G.column

section

open BinaryReduction

private abbrev largeCliquesForceGraphicFrame_aux_words (E Θ : Type) := E ⊕ Θ → 𝔽₂

private def largeCliquesForceGraphicFrame_aux_match (X : Set E) (D : Display E Θ) (B : BinarySpace E)
    (q : (E → 𝔽₂) →ₗ[𝔽₂] (Θ → 𝔽₂)) : BinarySpace E :=
  let a := (Relations.phys E Θ).comp (LinearMap.fst 𝔽₂ (largeCliquesForceGraphicFrame_aux_words E Θ) (E → 𝔽₂))
  let b := LinearMap.snd 𝔽₂ (largeCliquesForceGraphicFrame_aux_words E Θ) (E → 𝔽₂)
  let t := (Relations.marks E Θ).comp (LinearMap.fst 𝔽₂ (largeCliquesForceGraphicFrame_aux_words E Θ) (E → 𝔽₂))
  ((D.readout.prod B ⊓ ((only X).comap a ⊓ LinearMap.ker (t + q.comp b)))).map (a + b)

omit [Fintype E] [Fintype Θ] in
private theorem largeCliquesForceGraphicFrame_aux_matches (X : Set E) (D : Display E Θ) (B : BinarySpace E)
    (q : (E → 𝔽₂) →ₗ[𝔽₂] (Θ → 𝔽₂)) (z) :
    z ∈ largeCliquesForceGraphicFrame_aux_match X D B q ↔ ∃ (x : D.T) (y : E → 𝔽₂), y ∈ B ∧ support x.val ⊆ X ∧
      D.P x + q y = 0 ∧ x.val + y = z := by
  constructor
  · rintro ⟨⟨_,y⟩,⟨⟨⟨x,rfl⟩,hy⟩,hx,zero⟩,rfl⟩
    exact ⟨x,_,hy,mem_only.mp hx,LinearMap.mem_ker.mp zero,rfl⟩
  rintro ⟨x,y,hy,hx,h,rfl⟩
  exact ⟨(Sum.elim x.val (D.P x),y),⟨⟨⟨x,funext fun i ↦ by cases i <;> rfl⟩,hy⟩,
    mem_only.mpr hx,LinearMap.mem_ker.mpr h⟩,rfl⟩

private theorem largeCliquesForceGraphicFrame_aux_matchDist (X : Set E) (D D' : Display E Θ) (B : BinarySpace E)
    (q : (E → 𝔽₂) →ₗ[𝔽₂] (Θ → 𝔽₂)) :
    dist (largeCliquesForceGraphicFrame_aux_match X D B q) (largeCliquesForceGraphicFrame_aux_match X D' B q) ≤ dist D.readout D'.readout := by
  rw [dist_eq,dist_eq]
  exact (Binary.distance_map_le _ _ _).trans ((Binary.distance_inf_le _ _ _).trans
    (Binary.distance_prod_right _ _ _).le)

private theorem largeCliquesForceGraphicFrame_aux_kernelCost [FiniteDimensional 𝔽₂ W] (A : Submodule 𝔽₂ W)
    (f g : W →ₗ[𝔽₂] Z) [FiniteDimensional 𝔽₂ Z] {r : ℕ}
    (rank : finrank 𝔽₂ (A.map (g-f)) ≤ r) :
    Binary.distance (A ⊓ LinearMap.ker f) (A ⊓ LinearMap.ker g) ≤ r := by
  let U := A ⊓ LinearMap.ker f
  let V := A ⊓ LinearMap.ker g
  have cut (T : Submodule 𝔽₂ W) (le : T ≤ A)
      (sub : T ⊓ LinearMap.ker (g-f) ≤ U ⊓ V) : finrank 𝔽₂ T ≤ finrank 𝔽₂ ↥(U ⊓ V) + r := by
    have lo := (Submodule.finrank_mono (Submodule.map_mono (f := g-f) le)).trans rank
    have hi := Submodule.finrank_mono sub
    have dim := Binary.finrank_map_add_finrank_inf_ker T (g-f)
    omega
  apply (Binary.distance_le_iff _ _).mpr
  refine ⟨cut U inf_le_left ?_,cut V inf_le_left ?_⟩
  · intro z hz
    have eq := LinearMap.mem_ker.mp hz.2
    rw [LinearMap.sub_apply,sub_eq_zero] at eq
    exact ⟨hz.1,hz.1.1,LinearMap.mem_ker.mpr (eq.trans (LinearMap.mem_ker.mp hz.1.2))⟩
  intro z hz
  have eq := LinearMap.mem_ker.mp hz.2
  rw [LinearMap.sub_apply,sub_eq_zero] at eq
  exact ⟨⟨hz.1.1,LinearMap.mem_ker.mpr (eq.symm.trans (LinearMap.mem_ker.mp hz.1.2))⟩,hz.1⟩

end

section

open BinaryReduction

private def largeCliquesForceGraphicFrame_aux_sumMap (X : Set E) (f q : (E → 𝔽₂) →ₗ[𝔽₂] (Θ → 𝔽₂)) :=
  f.comp (Device.keep X) + q.comp (Device.keep Xᶜ)

omit [Fintype E] [Fintype Θ] in
private theorem largeCliquesForceGraphicFrame_aux_splitSum (X : Set E) (f q : (E → 𝔽₂) →ₗ[𝔽₂] (Θ → 𝔽₂))
    (x y : E → 𝔽₂) (hx : support x ⊆ X) (hy : support y ⊆ Xᶜ) :
    largeCliquesForceGraphicFrame_aux_sumMap X f q (x+y) = f x + q y := by
  have h (z : E → 𝔽₂) (S : Set E) (hz : support z ⊆ Sᶜ) : Device.keep S z = 0 := by
    exact Set.indicator_eq_zero.mpr (Set.disjoint_left.mpr fun i hi h' ↦ hz hi h')
  have left : Device.keep X x = x := Set.indicator_eq_self.mpr hx
  have right : Device.keep Xᶜ y = y := Set.indicator_eq_self.mpr hy
  rw [largeCliquesForceGraphicFrame_aux_sumMap,LinearMap.add_apply,LinearMap.comp_apply,LinearMap.comp_apply,
    map_add (Device.keep X),map_add (Device.keep Xᶜ),left,right,h y X hy,
    h x Xᶜ (by rwa [compl_compl]),zero_add,add_zero]

omit [Fintype E] [Fintype Θ] in
private theorem largeCliquesForceGraphicFrame_aux_matchEq (X : Set E) (D : Display E Θ) (B : BinarySpace E)
    (out : Pair.Supported B Xᶜ) (f : (E → 𝔽₂) →ₗ[𝔽₂] (Θ → 𝔽₂))
    (extn : ∀ x : D.T, f x.val = D.P x) (q : (E → 𝔽₂) →ₗ[𝔽₂] (Θ → 𝔽₂)) :
    largeCliquesForceGraphicFrame_aux_match X D B q = (Pair.onSet D.T X ⊔ B) ⊓ LinearMap.ker (largeCliquesForceGraphicFrame_aux_sumMap X f q) := by
  ext z
  rw [largeCliquesForceGraphicFrame_aux_matches,Submodule.mem_inf,Submodule.mem_sup,LinearMap.mem_ker]
  constructor
  · rintro ⟨x,y,hy,hx,eq,rfl⟩
    exact ⟨⟨_,Pair.mem_onSet.mpr ⟨x.property,hx⟩,_,hy,rfl⟩,by
      rwa [largeCliquesForceGraphicFrame_aux_splitSum _ _ _ _ _ hx (out y hy),extn]⟩
  rintro ⟨⟨x,hx,y,hy,rfl⟩,eq⟩
  obtain ⟨mem,supp⟩ := Pair.mem_onSet.mp hx
  refine ⟨⟨x,mem⟩,y,hy,supp,?_,rfl⟩
  rwa [largeCliquesForceGraphicFrame_aux_splitSum _ _ _ _ _ supp (out y hy),show f x = _ from extn ⟨x,mem⟩] at eq

private theorem largeCliquesForceGraphicFrame_aux_matchCost (X : Set E) (D : Display E Θ) (B : BinarySpace E)
    (out : Pair.Supported B Xᶜ) (f : (E → 𝔽₂) →ₗ[𝔽₂] (Θ → 𝔽₂))
    (extn : ∀ x : D.T, f x.val = D.P x) (q t : (E → 𝔽₂) →ₗ[𝔽₂] (Θ → 𝔽₂)) :
    dist (largeCliquesForceGraphicFrame_aux_match X D B q) (largeCliquesForceGraphicFrame_aux_match X D B t) ≤ finrank 𝔽₂ (B.map (t-q)) := by
  rw [largeCliquesForceGraphicFrame_aux_matchEq X D B out f extn,largeCliquesForceGraphicFrame_aux_matchEq X D B out f extn,dist_eq]
  apply largeCliquesForceGraphicFrame_aux_kernelCost
  apply Submodule.finrank_mono
  rintro _ ⟨v,hv,rfl⟩
  obtain ⟨x,hx,y,hy,rfl⟩ := Submodule.mem_sup.mp hv
  refine ⟨y,hy,?_⟩
  rw [LinearMap.sub_apply,LinearMap.sub_apply,largeCliquesForceGraphicFrame_aux_splitSum _ _ _ _ _ (Pair.mem_onSet.mp hx).2 (out _ hy),
    largeCliquesForceGraphicFrame_aux_splitSum _ _ _ _ _ (Pair.mem_onSet.mp hx).2 (out _ hy)]
  abel

end

omit [Fintype E] in
private theorem largeCliquesForceGraphicFrame_aux_sumPairs (X : Set E) (A B : BinarySpace E)
    (inside : Pair.Supported A X) (out : Pair.Supported B Xᶜ)
    (f q : (E → 𝔽₂) →ₗ[𝔽₂] (Θ → 𝔽₂)) (left : Pair.Mapping A f) (right : Pair.Mapping B q) :
    Pair.Mapping (A ⊔ B) (largeCliquesForceGraphicFrame_aux_sumMap X f q) := by
  constructor
  · intro w hw
    obtain ⟨x,hx,y,hy,rfl⟩ := Submodule.mem_sup.mp hw
    rw [largeCliquesForceGraphicFrame_aux_splitSum _ _ _ _ _ (inside _ hx) (out _ hy)]
    simp only [Pi.add_apply,Finset.sum_add_distrib,left.1 _ hx,right.1 _ hy,zero_add]
  intro w hw
  obtain ⟨x,hx,y,hy,rfl⟩ := Submodule.mem_sup.mp hw.1
  rw [largeCliquesForceGraphicFrame_aux_splitSum _ _ _ _ _ (inside _ hx) (out _ hy)]
  by_cases zero : x = 0
  · subst x
    rw [zero_add] at hw
    rw [map_zero,zero_add]
    exact right.2 y ⟨hy,hw.2.1,fun z hz ↦ hw.2.2 z (Submodule.mem_sup_right hz)⟩
  have dis : Disjoint (support x) (support y) := Set.disjoint_left.mpr fun i hi hj ↦
    out _ hy hj (inside _ hx hi)
  have sub : support x ⊆ support (x+y) := by rw [gainBalancingAtLargeCliqueModel_aux_union dis]; exact Set.subset_union_left
  have eq := Relations.bits_equal (Set.Subset.antisymm (hw.2.2 x (Submodule.mem_sup_left hx) zero sub) sub)
  have yz : y = 0 := add_left_cancel (eq.trans (add_zero _).symm)
  subst y
  rw [add_zero] at hw
  rw [map_zero,add_zero]
  exact left.2 x ⟨hx,zero,fun z hz ↦ hw.2.2 z (Submodule.mem_sup_left hz)⟩

omit [Fintype E] in
private theorem largeCliquesForceGraphicFrame_aux_parents {C : Type} (p : E → C) (c : C)
    (A B : BinarySpace E) (inside : Pair.Supported A (p ⁻¹' {c}))
    (ind : Clique.Independent B p) : Clique.Independent (A ⊔ B) p := by
  intro S v hv
  obtain ⟨x,hx,y,hy,rfl⟩ := Submodule.mem_sup.mp hv
  change Device.keep (p ⁻¹' S) (x+y) ∈ A ⊔ B
  rw [map_add]
  change (p ⁻¹' S).indicator x + (p ⁻¹' S).indicator y ∈ A ⊔ B
  refine Submodule.add_mem_sup ?_ (ind S y hy)
  by_cases h : c ∈ S
  · have sub : support x ⊆ p ⁻¹' S := fun i hi ↦
      show p i ∈ S from (show p i = c from inside x hx hi).symm ▸ h
    rwa [Set.indicator_eq_self.mpr sub]
  have dis : Disjoint (support x) (p ⁻¹' S) := Set.disjoint_left.mpr fun i hi hs ↦
    h ((show p i = c from inside x hx hi) ▸ (show p i ∈ S from hs))
  rw [Set.indicator_eq_zero.mpr dis]
  exact A.zero_mem

section

open BinaryReduction

omit [Fintype E] in
private theorem largeCliquesForceGraphicFrame_aux_displayPairs (D : Display E Θ) (even : EvenRelation D.readout) (pair : D.PairBound) :
    ∃ f : (E → 𝔽₂) →ₗ[𝔽₂] (Θ → 𝔽₂), (∀ x : D.T, f x.val = D.P x) ∧ Pair.Mapping D.T f := by
  obtain ⟨f,hf⟩ := D.P.exists_extend
  have val (x : D.T) : f x.val = D.P x := DFunLike.congr_fun hf x
  refine ⟨f,val,?_,?_⟩
  · intro x hx
    let a : D.T := ⟨x,hx⟩
    have mem : Sum.elim x (D.P a) ∈ D.readout := ⟨a,funext fun j ↦ by cases j <;> rfl⟩
    rw [Pair.sum_eq_support_card,Nat.card_coe_set_eq,ZMod.natCast_eq_zero_iff_even,
      show f x = D.P a from val a]
    exact even _ mem
  intro x hx
  rw [Nat.card_coe_set_eq,show f x = _ from val ⟨x,hx.1⟩]
  exact pair ⟨x,hx.1⟩ hx

private def largeCliquesForceGraphicFrame_aux_Patch (H : Hub E) (I : Set (Nodes H.T)) (V : BinarySpace E) (k : ℕ) : Prop :=
  ∃ (p : E → Option H.B) (O : Type) (_ : Fintype O) (D : Display E O)
    (B : BinarySpace E) (q : (E → 𝔽₂) →ₗ[𝔽₂] (O → 𝔽₂)) (Y : BinarySpace O),
    let X := p ⁻¹' {none}
    4 ≤ Nat.card O ∧ (∀ e b, largeCliquesForceGraphicFrame_aux_visible H I e b → p e = some b) ∧
    EvenRelation D.readout ∧ arrayRank D ≤ f k ∧
    Pair.Supported B Xᶜ ∧ Clique.Independent B p ∧
    Y ≤ ev O ∧ finrank 𝔽₂ Y ≤ f k ∧
    (∀ w, Elementary B w → ∃ z, ZeroOrPair z ∧ z - q w ∈ Y) ∧
    Binary.dual V = largeCliquesForceGraphicFrame_aux_match X D B q

section

open GraphicReadouts

variable {O : Type} [Fintype O]

omit [Fintype E] in
private theorem largeCliquesForceGraphicFrame_aux_parity (S : ReadoutRelation E O) :
    BinaryReduction.EvenRelation S ↔ GraphicReadouts.EvenRelation S := by
  refine forall_congr' fun x ↦ forall_congr' fun _ ↦ ?_
  change Even (support (x ∘ Sum.inr)).ncard ↔ (∑ i, (x ∘ Sum.inr) i) = 0
  rw [Pair.sum_eq_support_card,Nat.card_coe_set_eq,ZMod.natCast_eq_zero_iff_even]

end

theorem largeCliquesForceGraphicFrame_aux_repair (k : ℕ) :
    let r := GraphicReadouts.h₁ (f k) + 7 * f k
    ∀ {E : Type} [Fintype E] (H : Hub E) (I : Set (Nodes H.T)) (V : BinarySpace E),
      largeCliquesForceGraphicFrame_aux_Patch H I V k → ∃ (Y : BinarySpace E) (O : Type) (_ : Fintype O) (F : Frame E O),
        F.F.Represents Y ∧ dist V Y ≤ r ∧ largeCliquesForceGraphicFrame_aux_separated H I F := by
  rintro r E inst H I V ⟨p,O,fin,D,B,q,Y,large,tag,even,arr,out,ind,evY,size,near,matchV⟩
  let _ : Nonempty O := Fintype.card_pos_iff.mp (by rw [← Nat.card_eq_fintype_card]; omega)
  let X : Set E := p ⁻¹' {none}
  obtain ⟨R,dim,good⟩ := largeCliquesForceGraphicFrame_aux_exterior Y evY
  obtain ⟨t,pair,change⟩ := good B q near
  obtain ⟨D',light,cost,_,_,_,preserve⟩ := (graphicReadout (E := E) (O := O)).2.2.2 D _ arr
  have even' := (largeCliquesForceGraphicFrame_aux_parity D'.readout).mpr
    (preserve ((largeCliquesForceGraphicFrame_aux_parity D.readout).mp even))
  obtain ⟨a,extn,ok⟩ := largeCliquesForceGraphicFrame_aux_displayPairs D' even' light
  let T := Pair.onSet D'.T X
  have inside : Pair.Supported T X := Pair.supported_onSet _ _
  obtain ⟨U,finU,F,rep,refineCells⟩ := largeCliquesForceGraphicFrame_aux_assemble p (T ⊔ B) (largeCliquesForceGraphicFrame_aux_sumMap X a t)
    large (largeCliquesForceGraphicFrame_aux_parents p none T B inside ind) (largeCliquesForceGraphicFrame_aux_sumPairs X T B inside out a t (ok.onSet X) pair)
  refine ⟨Binary.dual (largeCliquesForceGraphicFrame_aux_match X D' B t),U,finU,F,?_,?_,?_⟩
  · rw [largeCliquesForceGraphicFrame_aux_matchEq X D' B out a extn]
    exact rep
  · have first := (largeCliquesForceGraphicFrame_aux_matchDist X D D' B q).trans cost
    have second := (largeCliquesForceGraphicFrame_aux_matchCost X D' B out a extn q t).trans
      ((Submodule.finrank_mono change).trans (dim.trans (Nat.mul_le_mul_left _ size)))
    rw [dist_eq,← Binary.distance_dual,Binary.dual_dual,matchV]
    exact (Binary.distance_triangle _ (largeCliquesForceGraphicFrame_aux_match X D' B q) _).trans (Nat.add_le_add first second)
  intro e e' b b' same he he'
  exact Option.some.inj ((tag e b he).symm.trans ((refineCells _ _ same).trans (tag e' b' he')))

end

section

open BinaryReduction

variable {A : Type} [Fintype A]

private def largeCliquesForceGraphicFrame_aux_clique (x : E → W) (ι : (A → 𝔽₂) →ₗ[𝔽₂] W) :=
  gainBalancingAtLargeCliqueModel_aux_rows (Sum.elim x (fun e : A × A ↦ ι (Cliques.pair e.1 e.2)))

-- Step 4. Pin the nonbasis positions on the inside of the enclosure.
private theorem largeCliquesForceGraphicFrame_aux_expose (x : E → W) (ι : (A → 𝔽₂) →ₗ[𝔽₂] W) (inj : Injective ι)
    (J : Set E) (T : BinarySpace E)
    (sees : ∀ z ∈ T, (∀ i ∈ J, z i = 0) → z = 0)
    (contains : ∀ z, combination x z ∈ ι.range → z ∈ T)
    (w : J → E → 𝔽₂) (slot : ∀ i j : J, w i j.val = if j = i then 1 else 0)
    (v : J → A → 𝔽₂) (read : ∀ i, ι (v i) = combination x (w i)) :
    layers (largeCliquesForceGraphicFrame_aux_clique v LinearMap.id) ≤ layers (largeCliquesForceGraphicFrame_aux_clique x ι) := by
  let C := (only Jᶜ).map (combination x)
  let P : Set (E ⊕ A × A) := Sum.inl '' Jᶜ
  let r : J ⊕ A × A → E ⊕ A × A := Sum.map Subtype.val id
  have kill (z) (_ : z ∈ (⊤ : BinarySpace A)) (h : (C.mkQ.comp ι) z = 0) : z = 0 := by
    rw [LinearMap.comp_apply,Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero] at h
    obtain ⟨a,ha,eq⟩ := h
    have zero := sees a (contains a ⟨z,eq.symm⟩)
      (fun i hi ↦ notMem_support.mp (fun h ↦ mem_only.mp ha h hi))
    exact inj (eq.symm.trans (by rw [zero,map_zero,map_zero]))
  have eval (l : W →ₗ[𝔽₂] 𝔽₂) (pin : ∀ i ∉ J, l (x i) = 0) (i : J) :
      l (x i.val) = l (ι (v i)) := by
    rw [read,gainBalancingAtLargeCliqueModel_aux_eval,dotProduct,Finset.sum_eq_single_of_mem i.val (Finset.mem_univ _)]
    · rw [slot i i,ite_eq_left rfl,mul_one]
    intro j _ ne
    by_cases hj : j ∈ J
    · have h : w i j = 0 := (slot i ⟨j,hj⟩).trans (ite_eq_right fun eq ↦ ne (congrArg Subtype.val eq))
      rw [h,mul_zero]
    rw [pin j hj,zero_mul]
  suffices Replication.copies (Block.center (largeCliquesForceGraphicFrame_aux_clique x ι) P) r = largeCliquesForceGraphicFrame_aux_clique v LinearMap.id by
    rw [← this]
    exact Readout.copyFlags _ _ _
  ext y
  unfold largeCliquesForceGraphicFrame_aux_clique
  rw [Replication.mem_copies,gainBalancingAtLargeCliqueModel_aux_mem]
  constructor
  · rintro ⟨z,hz,rfl⟩
    obtain ⟨mem,zero⟩ := Wing.mem_center_iff.mp hz
    obtain ⟨l,val⟩ := (gainBalancingAtLargeCliqueModel_aux_mem _ _).mp mem
    have pin (i) (hi : i ∉ J) : l (x i) = 0 := (val (.inl i)).symm.trans (zero _ ⟨i,hi,rfl⟩)
    refine ⟨l.comp ι,?_⟩
    rintro (i|e)
    · exact (val _).trans (eval l pin i)
    exact val _
  rintro ⟨a,ha⟩
  obtain ⟨b,hb⟩ := gainBalancingAtLargeCliqueModel_aux_factor ⊤ (C.mkQ.comp ι) a (fun z hz h ↦ by rw [kill z hz h,map_zero])
  let l := b.comp C.mkQ
  have extn (u) : l (ι u) = a u := hb u (Submodule.mem_top)
  have pin (i) (hi : i ∉ J) : l (x i) = 0 := by
    have mem : x i ∈ C := by
      refine ⟨Pi.single i 1,mem_only.mpr ?_,combination_single x i⟩
      intro j hj
      by_cases eq : j = i
      · exact eq.symm ▸ hi
      exact (hj (Pi.single_eq_of_ne eq _)).elim
    rw [show l = b.comp C.mkQ from rfl,LinearMap.comp_apply,
      show C.mkQ (x i) = 0 by rwa [Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero],map_zero]
  let z := fun e ↦ l (Sum.elim x (fun e : A × A ↦ ι (Cliques.pair e.1 e.2)) e)
  refine ⟨z,Wing.mem_center_iff.mpr ⟨(gainBalancingAtLargeCliqueModel_aux_mem _ _).mpr ⟨l,fun _ ↦ rfl⟩,?_⟩,?_⟩
  · rintro _ ⟨i,hi,rfl⟩
    exact pin i hi
  funext j
  rw [ha]
  cases j with
  | inl i => exact (eval l pin i).trans (extn _)
  | inr e => exact extn _

end

section

open BinaryReduction

variable {A : Type} [Fintype A]

private theorem largeCliquesForceGraphicFrame_aux_array [Nonempty A] (D : Display E Θ) (x : E → W)
    (ι : (A → 𝔽₂) →ₗ[𝔽₂] W) (inj : Injective ι)
    (j : (A → 𝔽₂) →ₗ[𝔽₂] (Θ → 𝔽₂)) (preserve : ∀ v, ZeroOrPair v → ZeroOrPair (j v))
    (contains : ∀ z, combination x z ∈ ι.range → z ∈ D.T)
    (decode : ∀ z : D.T, ∃ v ∈ ev A, ι v = combination x z.val ∧ D.P z = j v)
    {k : ℕ} (low : layers (largeCliquesForceGraphicFrame_aux_clique x ι) ≤ k) : arrayRank D ≤ f k := by
  apply csSup_le'
  rintro _ ⟨J,basis,rfl⟩
  have sees (z) (hz : z ∈ D.T) (h : ∀ i ∈ J, z i = 0) : z = 0 :=
    congrArg Subtype.val (basis.1 (a₁ := ⟨z,hz⟩) (a₂ := 0) (funext fun i ↦ h i i.property))
  choose w val using fun i : J ↦ basis.2 (fun b ↦ if b = i then 1 else 0)
  have slot (i b : J) : (w i).val b.val = if b = i then 1 else 0 := congrFun (val i) b
  choose v even read eq using fun i ↦ decode (w i)
  have small := (largeCliquesForceGraphicFrame_aux_expose x ι inj J D.T sees contains (fun i ↦ (w i).val) slot v read).trans low
  let S : J ⊕ A × A → A → 𝔽₂ := Sum.elim v (fun e ↦ Cliques.pair e.1 e.2)
  have evS : ∀ e, S e ∈ ev A := by
    rintro (i|e)
    · exact even i
    exact gainBalancingAtLargeCliqueModel_aux_evenPair _ _
  have all (a b : A) (_ : a ≠ b) : ∃ e, S e = Cliques.pair a b := ⟨.inr (a,b),rfl⟩
  obtain ⟨Y,dim,correct⟩ := gainBalancingAtLargeCliqueModel_aux_correct S evS all (k := k) small
  choose u mem z pair same using fun i ↦ correct (.inl i)
  let Q := j ∘ z
  let R := Submodule.span 𝔽₂ (Set.range fun i ↦ D.P (w i) - Q i)
  have sub : R ≤ Y.map j := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    have h : v i = u i + z i := same i
    exact ⟨u i,mem i,by change _ = D.P (w i) - j (z i); rw [eq,h,map_add,add_sub_cancel_right]⟩
  refine (Nat.sInf_le (show finrank 𝔽₂ R ∈ {r | ∃ (a : J → D.T) (Q : J → Θ → 𝔽₂),
      (∀ b c : J, (a b).val c.val = if c = b then 1 else 0) ∧
      (∀ b, (support (Q b)).ncard ≤ 2) ∧
      finrank 𝔽₂ (Submodule.span 𝔽₂ (Set.range fun b ↦ D.P (a b) - Q b)) = r}
    from ⟨w,Q,slot,fun i ↦ (hubLocalization_aux_evenBit (preserve _ (pair i))).2,rfl⟩)).trans ?_
  exact (Submodule.finrank_mono sub).trans ((Submodule.finrank_map_le _ _).trans dim)

end

section

open BinaryReduction

variable {A B N : Type}

def largeCliquesForceGraphicFrame_aux_point (N : Type) (s : A → W) : A ⊕ N → W × (N → 𝔽₂) :=
  Sum.elim (fun a ↦ (s a,0)) (fun u ↦ (0,hubLocalization_aux_unit u))

private def largeCliquesForceGraphicFrame_aux_left (N : Type) : (B → 𝔽₂) →ₗ[𝔽₂] (B ⊕ N → 𝔽₂) where
  toFun y := Sum.elim y 0
  map_add' _ _ := funext fun i ↦ by cases i <;> simp
  map_smul' _ _ := funext fun i ↦ by cases i <;> simp

private def largeCliquesForceGraphicFrame_aux_put (N : Type) (q : W →ₗ[𝔽₂] (B → 𝔽₂)) :
    (W × (N → 𝔽₂)) →ₗ[𝔽₂] (B ⊕ N → 𝔽₂) where
  toFun y := Sum.elim (q y.1) y.2
  map_add' _ _ := funext fun i ↦ by cases i <;> simp
  map_smul' _ _ := funext fun i ↦ by cases i <;> simp

private def largeCliquesForceGraphicFrame_aux_get (N : Type) (p : (B → 𝔽₂) →ₗ[𝔽₂] W) :
    (B ⊕ N → 𝔽₂) →ₗ[𝔽₂] W × (N → 𝔽₂) :=
  (p.comp (read 𝔽₂ Sum.inl)).prod (read 𝔽₂ Sum.inr)

private theorem largeCliquesForceGraphicFrame_aux_embed (N : Type) (i : B) :
    largeCliquesForceGraphicFrame_aux_left N (hubLocalization_aux_unit i) = hubLocalization_aux_unit (.inl i) := by
  funext j
  cases j <;> simp [largeCliquesForceGraphicFrame_aux_left,hubLocalization_aux_unit,Pi.single_apply]

private theorem largeCliquesForceGraphicFrame_aux_leftPairs (N : Type) (y : B → 𝔽₂) (hy : ZeroOrPair y) :
    ZeroOrPair (largeCliquesForceGraphicFrame_aux_left N y) := by
  rcases hy with rfl|⟨u,v,rfl⟩
  · exact .inl (map_zero _)
  refine .inr ⟨.inl u,.inl v,?_⟩
  change largeCliquesForceGraphicFrame_aux_left N (hubLocalization_aux_unit u + hubLocalization_aux_unit v) = _
  rw [map_add,largeCliquesForceGraphicFrame_aux_embed,largeCliquesForceGraphicFrame_aux_embed]
  rfl

private theorem largeCliquesForceGraphicFrame_aux_leftEven [Fintype B] [Fintype N] (Y : BinarySpace B) (even : Y ≤ ev B) :
    Y.map (largeCliquesForceGraphicFrame_aux_left N) ≤ ev (B ⊕ N) := by
  rintro _ ⟨y,hy,rfl⟩
  have h := LinearMap.mem_ker.mp (even hy)
  apply LinearMap.mem_ker.mpr
  simp only [LinearMap.sum_apply,LinearMap.proj_apply] at h ⊢
  simp [Fintype.sum_sum_type,largeCliquesForceGraphicFrame_aux_left,h]

private theorem largeCliquesForceGraphicFrame_aux_readPair (N : Type) (s : A → W)
    (q : W →ₗ[𝔽₂] (B → 𝔽₂)) (Y : BinarySpace B) (τ : A → B)
    (fix : ∀ i, q (s i) + hubLocalization_aux_unit (τ i) ∈ Y) (i : A ⊕ N) :
    hubLocalization_aux_unit (Sum.map τ id i) - largeCliquesForceGraphicFrame_aux_put N q (largeCliquesForceGraphicFrame_aux_point N s i) ∈ Y.map (largeCliquesForceGraphicFrame_aux_left N) := by
  cases i with
  | inl a =>
    refine ⟨_,fix a,?_⟩
    rw [map_add,largeCliquesForceGraphicFrame_aux_embed]
    change largeCliquesForceGraphicFrame_aux_left N (q (s a)) + hubLocalization_aux_unit (.inl (τ a)) = hubLocalization_aux_unit (.inl (τ a)) - largeCliquesForceGraphicFrame_aux_left N (q (s a))
    rw [sub_eq_add_neg,neg_eq_of_add_eq_zero_left (hubLocalization_aux_twice _),add_comm]
  | inr u =>
    have eq : largeCliquesForceGraphicFrame_aux_put N q (largeCliquesForceGraphicFrame_aux_point N s (.inr u)) = hubLocalization_aux_unit (Sum.inr u) := by
      funext i
      cases i <;> simp [largeCliquesForceGraphicFrame_aux_put,largeCliquesForceGraphicFrame_aux_point,hubLocalization_aux_unit,Pi.single_apply]
    rw [eq,Sum.map_inr,id_eq,sub_self]
    exact Submodule.zero_mem _

end

section

open BinaryReduction

private theorem largeCliquesForceGraphicFrame_aux_proj {I J : Type} [Fintype I] [Fintype J] (x : I → W) (r : J → I) :
    layers (gainBalancingAtLargeCliqueModel_aux_rows (x ∘ r)) ≤ layers (gainBalancingAtLargeCliqueModel_aux_rows x) := by
  suffices Replication.copies (Block.center (gainBalancingAtLargeCliqueModel_aux_rows x) ∅) r = gainBalancingAtLargeCliqueModel_aux_rows (x ∘ r) by
    rw [← this]
    exact Readout.copyFlags _ _ _
  ext y
  rw [Replication.mem_copies,gainBalancingAtLargeCliqueModel_aux_mem]
  constructor
  · rintro ⟨z,hz,rfl⟩
    obtain ⟨a,h⟩ := (gainBalancingAtLargeCliqueModel_aux_mem _ _).mp (Wing.mem_center_iff.mp hz).1
    exact ⟨a,fun i ↦ h (r i)⟩
  rintro ⟨a,h⟩
  exact ⟨fun i ↦ a (x i),Wing.mem_center_iff.mpr
    ⟨(gainBalancingAtLargeCliqueModel_aux_mem _ _).mpr ⟨a,fun _ ↦ rfl⟩,by simp⟩,(funext h).symm⟩

variable {A B N : Type} [Fintype A] [Fintype B] [Fintype N]

private def largeCliquesForceGraphicFrame_aux_inside (N : Type) (x : E → W) (p : (B → 𝔽₂) →ₗ[𝔽₂] W)
    (q : W →ₗ[𝔽₂] (B → 𝔽₂)) : Display E (B ⊕ N) where
  T := p.range.comap (combination x)
  P := (largeCliquesForceGraphicFrame_aux_left N).comp (q.comp ((combination x).comp (p.range.comap (combination x)).subtype))

private theorem largeCliquesForceGraphicFrame_aux_insideRank [Nonempty B] (N : Type) [Fintype N] (x : E → W)
    (p : (B → 𝔽₂) →ₗ[𝔽₂] W) (q : W →ₗ[𝔽₂] (B → 𝔽₂)) (l : W →ₗ[𝔽₂] 𝔽₂)
    (inv : Function.LeftInverse q p) (unit : ∀ i, l (p (hubLocalization_aux_unit i)) = 1)
    (zero : ∀ i, l (x i) = 0) {k : ℕ} (low : layers (largeCliquesForceGraphicFrame_aux_clique x p) ≤ k) :
    EvenRelation (largeCliquesForceGraphicFrame_aux_inside N x p q).readout ∧ arrayRank (largeCliquesForceGraphicFrame_aux_inside N x p q) ≤ f k := by
  let D := largeCliquesForceGraphicFrame_aux_inside N x p q
  have decode (z : D.T) : ∃ v ∈ ev B, p v = combination x z.val ∧ D.P z = largeCliquesForceGraphicFrame_aux_left N v := by
    obtain ⟨y,eq⟩ : combination x z.val ∈ p.range := z.property
    refine ⟨y,?_,eq,?_⟩
    · have h : (∑ i, y i • hubLocalization_aux_unit i) = y := by
        funext i
        simp [hubLocalization_aux_unit,Finset.sum_apply,Pi.single_apply]
      have value : l (p y) = ∑ i, y i := by
        conv_lhs => rw [← h]
        simp [unit]
      apply LinearMap.mem_ker.mpr
      simp only [LinearMap.sum_apply,LinearMap.proj_apply,← value,eq,gainBalancingAtLargeCliqueModel_aux_eval,zero]
      exact zero_dotProduct _
    change largeCliquesForceGraphicFrame_aux_left N (q (combination x z.val)) = _
    rw [← eq,inv y]
  refine ⟨?_,largeCliquesForceGraphicFrame_aux_array D x p inv.injective (largeCliquesForceGraphicFrame_aux_left N) (largeCliquesForceGraphicFrame_aux_leftPairs N) (fun _ h ↦ h) decode low⟩
  rintro _ ⟨z,rfl⟩
  obtain ⟨y,hy,_,eq⟩ := decode z
  have mem : D.P z ∈ ev (B ⊕ N) := largeCliquesForceGraphicFrame_aux_leftEven (ev B) le_rfl ⟨y,hy,eq.symm⟩
  have h := LinearMap.mem_ker.mp mem
  simp only [LinearMap.sum_apply,LinearMap.proj_apply,Pair.sum_eq_support_card,Nat.card_coe_set_eq,
    ZMod.natCast_eq_zero_iff_even] at h
  exact h

end

section

open BinaryReduction

variable {A B N : Type}

omit [Fintype E] in
private theorem largeCliquesForceGraphicFrame_aux_pieces {X : Set E} (x y : E → 𝔽₂)
    (hx : support x ⊆ X) (hy : support y ⊆ Xᶜ) :
    Device.keep X (x+y) = x ∧ Device.keep Xᶜ (x+y) = y := by
  have hz (z : E → 𝔽₂) (S : Set E) (h : support z ⊆ Sᶜ) : Device.keep S z = 0 :=
    Set.indicator_eq_zero.mpr (Set.disjoint_left.mpr fun _ h₁ h₂ ↦ h h₁ h₂)
  rw [map_add,map_add,hz y X hy,hz x Xᶜ (by rwa [compl_compl]),add_zero,zero_add]
  exact ⟨Set.indicator_eq_self.mpr hx,Set.indicator_eq_self.mpr hy⟩

private theorem largeCliquesForceGraphicFrame_aux_matchInside (X : Set E) (x : E → W)
    (p : (B → 𝔽₂) →ₗ[𝔽₂] W) (q : W →ₗ[𝔽₂] (B → 𝔽₂)) (inv : Function.LeftInverse q p)
    (T : BinarySpace E) (out : Pair.Supported T Xᶜ)
    (t : (E → 𝔽₂) →ₗ[𝔽₂] W × (N → 𝔽₂))
    (back : ∀ v ∈ T, largeCliquesForceGraphicFrame_aux_get N p (largeCliquesForceGraphicFrame_aux_put N q (t v)) = t v) (z : E → 𝔽₂) :
    z ∈ largeCliquesForceGraphicFrame_aux_match X (largeCliquesForceGraphicFrame_aux_inside N x p q) T ((largeCliquesForceGraphicFrame_aux_put N q).comp t) ↔
      Device.keep Xᶜ z ∈ T ∧ (combination x (Device.keep X z),0) + t (Device.keep Xᶜ z) = 0 := by
  rw [largeCliquesForceGraphicFrame_aux_matches]
  constructor
  · rintro ⟨a,y,hy,ha,zero,rfl⟩
    obtain ⟨left,right⟩ := largeCliquesForceGraphicFrame_aux_pieces a.val y ha (out _ hy)
    rw [left,right]
    refine ⟨hy,?_⟩
    have h := congrArg (largeCliquesForceGraphicFrame_aux_get N p) zero
    have eq : largeCliquesForceGraphicFrame_aux_get N p ((largeCliquesForceGraphicFrame_aux_inside N x p q).P a) = (combination x a.val,0) := by
      obtain ⟨v,eq⟩ : combination x a.val ∈ p.range := a.property
      change (p (q (combination x a.val)), (0 : N → 𝔽₂)) = _
      rw [← eq,inv v]
    rwa [map_add,eq,LinearMap.comp_apply,back _ hy,map_zero] at h
  rintro ⟨hy,zero⟩
  let a := Device.keep X z
  let y := Device.keep Xᶜ z
  have mem : combination x a ∈ p.range := by
    have eq : combination x a + (t y).1 = 0 := congrArg Prod.fst zero
    obtain ⟨v,h⟩ : (t y).1 ∈ p.range := ⟨_,congrArg Prod.fst (back y hy)⟩
    exact ⟨-v,by rw [map_neg,h]; exact (eq_neg_of_add_eq_zero_left eq).symm⟩
  refine ⟨⟨a,mem⟩,y,hy,Set.support_indicator_subset,?_,?_⟩
  · have h := congrArg (largeCliquesForceGraphicFrame_aux_put N q) zero
    rw [map_add,map_zero] at h
    exact h
  funext e
  by_cases h : e ∈ X <;> simp [a,y,Device.keep,h]

private theorem largeCliquesForceGraphicFrame_aux_outsidePairs (s : A → W) (Y : BinarySpace B)
    (p : (B → 𝔽₂) →ₗ[𝔽₂] W) (q : W →ₗ[𝔽₂] (B → 𝔽₂)) (τ : A → B)
    (fix : ∀ i, q (s i) + hubLocalization_aux_unit (τ i) ∈ Y) (inv : ∀ i, p (q (s i)) = s i)
    (T : BinarySpace E) (t : (E → 𝔽₂) →ₗ[𝔽₂] W × (N → 𝔽₂))
    (reads : ∀ w, Elementary T w → ∃ i j, t w = largeCliquesForceGraphicFrame_aux_point N s i + largeCliquesForceGraphicFrame_aux_point N s j) :
    (∀ v ∈ T, largeCliquesForceGraphicFrame_aux_get N p (largeCliquesForceGraphicFrame_aux_put N q (t v)) = t v) ∧
      ∀ w, Elementary T w → ∃ z, ZeroOrPair z ∧
        z - ((largeCliquesForceGraphicFrame_aux_put N q).comp t) w ∈ Y.map (largeCliquesForceGraphicFrame_aux_left N) := by
  have unit (i) : largeCliquesForceGraphicFrame_aux_get N p (largeCliquesForceGraphicFrame_aux_put N q (largeCliquesForceGraphicFrame_aux_point N s i)) = largeCliquesForceGraphicFrame_aux_point N s i := by
    cases i with
    | inl a => exact Prod.ext (inv a) rfl
    | inr u =>
      change (p (q 0),hubLocalization_aux_unit u) = (0,hubLocalization_aux_unit u)
      rw [map_zero,map_zero]
  constructor
  · let L := ((largeCliquesForceGraphicFrame_aux_get N p).comp (largeCliquesForceGraphicFrame_aux_put N q)).comp t - t
    have le : T ≤ L.ker := by
      refine (Relations.span_elementary _).trans (Submodule.span_le.mpr ?_)
      intro w hw
      obtain ⟨i,j,eq⟩ := reads _ hw
      apply LinearMap.mem_ker.mpr
      unfold L
      rw [LinearMap.sub_apply,sub_eq_zero,LinearMap.comp_apply,LinearMap.comp_apply,eq,
        map_add,map_add,unit,unit]
    exact fun v hv ↦ sub_eq_zero.mp (LinearMap.mem_ker.mp (le hv))
  intro w hw
  obtain ⟨i,j,eq⟩ := reads w hw
  refine ⟨Cliques.pair (Sum.map τ id i) (Sum.map τ id j),.inr ⟨_,_,rfl⟩,?_⟩
  have h := (Y.map (largeCliquesForceGraphicFrame_aux_left N)).add_mem (largeCliquesForceGraphicFrame_aux_readPair N s q Y τ fix i) (largeCliquesForceGraphicFrame_aux_readPair N s q Y τ fix j)
  rw [LinearMap.comp_apply,eq,map_add,Cliques.pair]
  rw [sub_add_sub_comm] at h
  exact h

end

-- The interior columns and the terminal clique are read in the quotient.
-- Remaining exterior vertices have independent coordinates.
def largeCliquesForceGraphicFrame_aux_Junction (H : Hub E) (I : Set (Nodes H.T)) (V : BinarySpace E) (k : ℕ) : Prop :=
  ∃ (tag : E → Option H.B) (A N W : Type) (_ : Fintype A) (_ : Fintype N)
      (_ : AddCommGroup W) (_ : Module 𝔽₂ W) (s : A → W) (x : E → W)
      (l : W →ₗ[𝔽₂] 𝔽₂) (S : Set A) (T : BinarySpace E)
      (t : (E → 𝔽₂) →ₗ[𝔽₂] W × (N → 𝔽₂)),
    let X := tag ⁻¹' {none}
    (∀ e b, largeCliquesForceGraphicFrame_aux_visible H I e b → tag e = some b) ∧
    (∀ i, l (s i) = 1) ∧ (∀ i, l (x i) = 0) ∧ LinearIndepOn 𝔽₂ s S ∧
    4 * 2 ^ f k < S.ncard ∧
    layers (gainBalancingAtLargeCliqueModel_aux_rows (Sum.elim x (fun e : A × A ↦ s e.1 + s e.2))) ≤ k ∧
    Pair.Supported T Xᶜ ∧ Clique.Independent T tag ∧
    (∀ w, Elementary T w → ∃ i j, t w = largeCliquesForceGraphicFrame_aux_point N s i + largeCliquesForceGraphicFrame_aux_point N s j) ∧
    ∀ z, z ∈ Binary.dual V ↔ Device.keep Xᶜ z ∈ T ∧
      (combination x (Device.keep X z),0) + t (Device.keep Xᶜ z) = 0

theorem largeCliquesForceGraphicFrame_aux_terminals (H : Hub E) (I : Set (Nodes H.T)) (V : BinarySpace E)
    {k : ℕ} (h : largeCliquesForceGraphicFrame_aux_Junction H I V k) : largeCliquesForceGraphicFrame_aux_Patch H I V k := by
  obtain ⟨tag,A,N,U,finA,finN,addU,modU,s,x,l,S,T,t,visible,one,zero,ind,large,minor,out,sep,
    reads,dep⟩ := h
  let X := tag ⁻¹' {none}
  let a := Sum.elim x (fun e : A × A ↦ s e.1 + s e.2)
  have low : layers (hubLocalization_aux_pairs s) ≤ k := (largeCliquesForceGraphicFrame_aux_proj a Sum.inr).trans minor
  obtain ⟨B,p,q,sub,inv,unit,rep⟩ := hubLocalization_aux_basis s S ind
  have big := large.trans_le (Set.ncard_le_ncard sub)
  rw [← Nat.card_coe_set_eq,Nat.card_eq_fintype_card] at big
  let _ : Nonempty B := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨Y,τ,size,even,_,correct⟩ := hubLocalization_aux_affine s p q l one inv unit rep low big
  have newLow : layers (largeCliquesForceGraphicFrame_aux_clique x p) ≤ k := by
    let r : E ⊕ B × B → E ⊕ A × A := Sum.map id (Prod.map Subtype.val Subtype.val)
    have eq : Sum.elim x (fun e : B × B ↦ p (Cliques.pair e.1 e.2)) = a ∘ r := by
      funext e
      cases e with
      | inl i => rfl
      | inr e =>
        change p (hubLocalization_aux_unit e.1 + hubLocalization_aux_unit e.2) = s e.1.val + s e.2.val
        rw [map_add,unit,unit]
    rw [largeCliquesForceGraphicFrame_aux_clique,eq]
    exact (largeCliquesForceGraphicFrame_aux_proj a r).trans minor
  obtain ⟨evD,arr⟩ := largeCliquesForceGraphicFrame_aux_insideRank N x p q l inv (fun i ↦ by rw [unit,one]) zero newLow
  obtain ⟨back,near⟩ := largeCliquesForceGraphicFrame_aux_outsidePairs s Y p q τ correct rep T t reads
  have card : 4 ≤ Nat.card (B ⊕ N) := by
    have enough := Nat.mul_le_mul_left 4 (Nat.one_le_pow (f k) 2 (by decide))
    rw [Nat.card_eq_fintype_card,Fintype.card_sum]
    omega
  refine ⟨tag,B ⊕ N,inferInstance,largeCliquesForceGraphicFrame_aux_inside N x p q,T,(largeCliquesForceGraphicFrame_aux_put N q).comp t,Y.map (largeCliquesForceGraphicFrame_aux_left N),card,
    visible,evD,arr,out,sep,largeCliquesForceGraphicFrame_aux_leftEven Y even,(Submodule.finrank_map_le _ _).trans size,near,?_⟩
  ext z
  exact (dep z).trans (largeCliquesForceGraphicFrame_aux_matchInside X x p q inv T out t back z).symm

section

variable (H : Hub E) (I : Set (Nodes H.T))

def largeCliquesForceGraphicFrame_aux_ext (b : H.B) := ∃ u ∈ H.T b, Sum.inl u ∉ I

def largeCliquesForceGraphicFrame_aux_tag (j : H.C) : Option H.B :=
  (H.group j).filter (fun b ↦ decide (largeCliquesForceGraphicFrame_aux_ext H I b))

def largeCliquesForceGraphicFrame_aux_index (e : E) := largeCliquesForceGraphicFrame_aux_tag H I (H.component e)

def largeCliquesForceGraphicFrame_aux_interior : Set E := largeCliquesForceGraphicFrame_aux_index H I ⁻¹' {none}

abbrev largeCliquesForceGraphicFrame_aux_private := LinearMap.ker (combination H.priv)

abbrev largeCliquesForceGraphicFrame_aux_exteriorSpace := Pair.onSet (largeCliquesForceGraphicFrame_aux_private H) (largeCliquesForceGraphicFrame_aux_interior H I)ᶜ

omit [Fintype E] in
theorem largeCliquesForceGraphicFrame_aux_tagged (j : H.C) (b : H.B) :
    largeCliquesForceGraphicFrame_aux_tag H I j = some b ↔ H.group j = some b ∧ largeCliquesForceGraphicFrame_aux_ext H I b := by
  unfold largeCliquesForceGraphicFrame_aux_tag
  cases h : H.group j with
  | none => simp
  | some c =>
    by_cases hc : largeCliquesForceGraphicFrame_aux_ext H I c
    · simp [Option.filter,hc]
      exact fun eq ↦ eq ▸ hc
    · simp [Option.filter,hc]
      exact fun eq ↦ eq ▸ hc

omit [Fintype E] in
theorem largeCliquesForceGraphicFrame_aux_exteriorTag (e : E) (he : e ∉ largeCliquesForceGraphicFrame_aux_interior H I) :
    ∃ b, H.group (H.component e) = some b ∧ largeCliquesForceGraphicFrame_aux_ext H I b := by
  cases h : largeCliquesForceGraphicFrame_aux_tag H I (H.component e) with
  | none => exact (he h).elim
  | some b => exact ⟨b,(largeCliquesForceGraphicFrame_aux_tagged H I _ _).mp h⟩

omit [Fintype E] in
theorem largeCliquesForceGraphicFrame_aux_visibleTag (e : E) (b : H.B) (h : largeCliquesForceGraphicFrame_aux_visible H I e b) :
    largeCliquesForceGraphicFrame_aux_index H I e = some b := by
  obtain ⟨v,hv⟩ := (Set.ncard_pos (Set.toFinite _)).mp (lt_of_lt_of_le (by decide : 0 < 2) h.2)
  exact (largeCliquesForceGraphicFrame_aux_tagged H I _ _).mpr ⟨h.1,v,hv⟩

theorem largeCliquesForceGraphicFrame_aux_value (y : E → W) (z : E → 𝔽₂) :
    combination y z = ∑ e with z e ≠ 0, y e := by
  rw [combination,LinearMap.sum_apply,Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro e _
  by_cases h : z e = 0
  · simp [h]
  simp [Relations.nz_one h]

theorem largeCliquesForceGraphicFrame_aux_blockSum {V : BinarySpace E} {d : ℕ}
    (pres : H.Presentation V d) (z : E → 𝔽₂) (C : Set H.C) (j : H.C) :
    combination H.priv ((H.component ⁻¹' C).indicator z) j =
      if j ∈ C then combination H.priv z j else 0 := by
  have off := pres.2.2.2.2.1
  rw [combination,LinearMap.sum_apply,Finset.sum_apply,LinearMap.sum_apply,Finset.sum_apply]
  by_cases hj : j ∈ C
  · rw [ite_eq_left hj]
    apply Finset.sum_congr rfl
    intro e _
    by_cases h : H.component e = j
    · rw [LinearMap.smulRight_apply,LinearMap.proj_apply,Set.indicator_of_mem (show e ∈ H.component ⁻¹' C from show H.component e ∈ C by rwa [h])]
      rfl
    simp only [LinearMap.smulRight_apply,Pi.smul_apply,off e j h,smul_zero]
  rw [ite_eq_right hj]
  apply Finset.sum_eq_zero
  intro e _
  by_cases h : H.component e = j
  · simp [Set.indicator,h,hj]
  simp only [LinearMap.smulRight_apply,Pi.smul_apply,off e j h,smul_zero]

theorem largeCliquesForceGraphicFrame_aux_splitPrivate {V : BinarySpace E} {d : ℕ} (pres : H.Presentation V d) :
    Clique.Independent (largeCliquesForceGraphicFrame_aux_private H) H.component := by
  intro C z hz
  apply LinearMap.mem_ker.mpr
  funext j
  rw [largeCliquesForceGraphicFrame_aux_blockSum H pres,LinearMap.mem_ker.mp hz]
  simp

theorem largeCliquesForceGraphicFrame_aux_piecesInd {V : BinarySpace E} {d : ℕ} (pres : H.Presentation V d) :
    Clique.Independent (largeCliquesForceGraphicFrame_aux_exteriorSpace H I) (largeCliquesForceGraphicFrame_aux_index H I) := by
  intro C z hz
  obtain ⟨mem,sub⟩ := Pair.mem_onSet.mp hz
  exact Pair.mem_onSet.mpr ⟨largeCliquesForceGraphicFrame_aux_splitPrivate H pres (largeCliquesForceGraphicFrame_aux_tag H I ⁻¹' C) z mem,
    fun i hi ↦ sub (by
      have h := Set.support_indicator_subset hi
      rw [mem_support,Set.indicator_of_mem h] at hi
      exact hi)⟩

theorem largeCliquesForceGraphicFrame_aux_connected {V : BinarySpace E} {d : ℕ} (pres : H.Presentation V d) (j : H.C) :
    Clique.Component (largeCliquesForceGraphicFrame_aux_private H) (H.component ⁻¹' {j}) := by
  obtain ⟨e,he⟩ := H.onto j
  refine ⟨⟨e,he⟩,largeCliquesForceGraphicFrame_aux_splitPrivate H pres {j},?_⟩
  intro R sub ne split
  apply Set.Subset.antisymm sub
  intro a ha
  by_contra no
  obtain ⟨b,hb⟩ := ne
  obtain ⟨S,⟨_,zero⟩,bad⟩ := pres.2.2.2.1 j R ⟨b,hb,sub hb⟩ ⟨a,no,ha⟩
  let z := (S : Set E).indicator (1 : E → 𝔽₂)
  have mem : z ∈ largeCliquesForceGraphicFrame_aux_private H := by
    rw [largeCliquesForceGraphicFrame_aux_private,LinearMap.mem_ker,largeCliquesForceGraphicFrame_aux_value]
    simpa [z,Set.indicator] using zero
  have sum := LinearMap.mem_ker.mp (split z mem)
  rw [largeCliquesForceGraphicFrame_aux_value] at sum
  have eq : Finset.univ.filter (fun i ↦ R.indicator z i ≠ 0) = S.filter (· ∈ R) := by
    ext i
    by_cases h : i ∈ R <;> simp [Set.indicator,h,z]
  exact bad (eq ▸ sum)

end

section

variable (H : Hub E)

abbrev largeCliquesForceGraphicFrame_aux_on (j : H.C) := Pair.onSet (largeCliquesForceGraphicFrame_aux_private H) (H.component ⁻¹' {j})

theorem largeCliquesForceGraphicFrame_aux_read (j : H.C) (b : H.B) (tag : H.group j = some b)
    (z) (hz : Pair.Elementary (largeCliquesForceGraphicFrame_aux_on H j) z) :
    H.Reads b (combination H.column z).1 ∧
      support (combination H.column z).1.1 ⊆ H.T b := by
  let S := Finset.univ.filter (fun e ↦ z e ≠ 0)
  have iff (e) : e ∈ S ↔ e ∈ support z := by simp [S]
  obtain ⟨mem,sub⟩ := Pair.mem_onSet.mp hz.1
  have dep : Dependency H.component H.priv j S :=
    ⟨fun e he ↦ sub ((iff e).mp he),(largeCliquesForceGraphicFrame_aux_value _ _).symm.trans (LinearMap.mem_ker.mp mem)⟩
  have read : H.reading S = (combination H.column z).1 := congrArg Prod.fst (largeCliquesForceGraphicFrame_aux_value H.column z).symm
  refine ⟨⟨j,S,tag,⟨dep,?_,?_⟩,read⟩,?_⟩
  · obtain ⟨e,h⟩ := Function.ne_iff.mp hz.2.1
    exact ⟨e,(iff e).mpr h⟩
  · intro T ht ne d
    let y := (T : Set E).indicator (1 : E → 𝔽₂)
    have sy : support y = (T : Set E) := by ext; simp [y]
    have my : y ∈ largeCliquesForceGraphicFrame_aux_on H j := by
      apply Pair.mem_onSet.mpr
      constructor
      · rw [largeCliquesForceGraphicFrame_aux_private,LinearMap.mem_ker,largeCliquesForceGraphicFrame_aux_value]
        simpa [y,Set.indicator] using d.2
      rw [sy]
      exact fun e h ↦ d.1 e h
    obtain ⟨e,he⟩ := ne
    have ny : y ≠ 0 := fun eq ↦ by simpa [y,Set.indicator,he] using congrFun eq e
    have rev := hz.2.2 y my ny (by
      rw [sy]
      exact fun i hi ↦ (iff i).mp (ht.1 hi))
    rw [sy] at rev
    exact ht.2 fun i hi ↦ rev ((iff i).mp hi)
  intro u hu
  refine ⟨j,tag,S,dep,?_⟩
  rw [← read,Hub.reading,Prod.fst_sum,Prod.fst_sum] at hu
  exact hu

theorem largeCliquesForceGraphicFrame_aux_splitWord {V : BinarySpace E} {d : ℕ}
    (pres : H.Presentation V d) (j : H.C) (u : H.O) (hu : u ∈ H.contact j)
    (z) (hz : Pair.Elementary (largeCliquesForceGraphicFrame_aux_on H j) z) (zero : (combination H.column z).1.1 = 0) :
    ∃ y, Pair.Elementary (largeCliquesForceGraphicFrame_aux_on H j) y ∧ Pair.Elementary (largeCliquesForceGraphicFrame_aux_on H j) (z+y) ∧
      (combination H.column y).1.1 u ≠ 0 := by
  let g := (LinearMap.proj u).comp
    ((LinearMap.fst 𝔽₂ _ _).comp ((LinearMap.fst _ _ _).comp (combination H.column)))
  obtain ⟨S,dep,live⟩ := hu
  let a := (S : Set E).indicator (1 : E → 𝔽₂)
  have mem : a ∈ largeCliquesForceGraphicFrame_aux_on H j := by
    apply Pair.mem_onSet.mpr
    refine ⟨?_,fun e he ↦ dep.1 e (Set.support_indicator_subset he)⟩
    rw [largeCliquesForceGraphicFrame_aux_private,LinearMap.mem_ker,largeCliquesForceGraphicFrame_aux_value]
    simpa [a,Set.indicator] using dep.2
  have hit : g a ≠ 0 := by
    change (combination H.column a).1.1 u ≠ 0
    rw [largeCliquesForceGraphicFrame_aux_value,Prod.fst_sum,Prod.fst_sum]
    simpa [a,Set.indicator] using live
  obtain ⟨y,cross,ny⟩ := Clique.growWord _ _ (largeCliquesForceGraphicFrame_aux_connected H pres j) z hz g
    (congrFun zero u) ⟨a,mem,hit⟩
  change g y ≠ 0 at ny
  let P := Pair.onSet (largeCliquesForceGraphicFrame_aux_on H j) (support z ∪ support y)
  have pz : z ∈ P := Pair.mem_onSet.mpr ⟨hz.1,Set.subset_union_left⟩
  have py : y ∈ P := Pair.mem_onSet.mpr ⟨cross.1,Set.subset_union_right⟩
  have all := (Clique.wordPlane _ _ _ hz cross).2
  refine ⟨y,all y py (fun e ↦ ny (by rw [e,map_zero])),all _ (P.add_mem pz py) ?_,ny⟩
  intro h
  have val : g z = 0 := congrFun zero u
  have eq := congrArg g h
  rw [map_add,map_zero,val,zero_add] at eq
  exact ny eq

end
end
end GroupOptimization.DeltaModularIP
end
