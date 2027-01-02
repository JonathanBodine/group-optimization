import GroupOptimization.DeltaModularIP.BinaryReductionAndRegularity.LayersAndPackingHelpers
import GroupOptimization.DeltaModularIP.LargeCliquesGridsAndWalls.GainBalancingAtLargeCliqueModelHelpers.Active
import GroupOptimization.DeltaModularIP.Shared.Clique.SeamRelation

noncomputable section

namespace GroupOptimization.DeltaModularIP

open Module Function Filter
open scoped Classical
local notation "𝔽₂" => ZMod 2
open Cliques Shared

section

open Shared.Terminal

variable {E Θ W : Type} [Fintype E] [Fintype Θ] [AddCommGroup W] [Module 𝔽₂ W]

private theorem gainBalancingAtLargeCliqueModel_aux_gains (F : Frame E Θ) (Y V : BinarySpace E)
    (rep : F.F.Represents Y) {t : ℕ} (low : dist V Y ≤ t) :
    ∃ (g : ℕ) (η : E → Cliques.Bits g), g ≤ t ∧ F.Gained V η t := by
  obtain ⟨T,ht⟩ := (V ⊓ Y).exists_isCompl
  let P := T ⊓ V
  have sp : (V ⊓ Y) ⊔ P = V := by
    rw [← sup_inf_assoc_of_le T inf_le_left, ht.sup_eq_top,top_inf_eq]
  have space : (V ⊓ Y) ⊓ P = ⊥ := by
    rw [show P = T ⊓ V from rfl,← inf_assoc,ht.inf_eq_bot,bot_inf_eq]
  let g := finrank 𝔽₂ P
  have size : g ≤ t := by
    have h := Submodule.finrank_sup_add_finrank_inf_eq (V ⊓ Y) P
    rw [sp,space,finrank_bot] at h
    unfold dist at low
    dsimp only [g]
    omega
  let b := Module.finBasis 𝔽₂ P
  let η (e : E) (i : Fin g) := (b i).val e
  let x (e : E) := (F.F.column e, η e)
  let K := (Binary.dual V).map (combination x)
  have old : Y = gainBalancingAtLargeCliqueModel_aux_rows F.F.column := by
    ext z
    rw [rep, gainBalancingAtLargeCliqueModel_aux_mem]
  have included : V ≤ gainBalancingAtLargeCliqueModel_aux_rows x := by
    rw [← sp]
    apply sup_le
    · intro v hv
      obtain ⟨a,ha⟩ := (rep _).mp hv.2
      exact (gainBalancingAtLargeCliqueModel_aux_mem x v).mpr ⟨a.comp (LinearMap.fst _ _ _),ha⟩
    intro v hv
    let w : P := ⟨v,hv⟩
    let a := ∑ i : Fin g, b.repr w i • (LinearMap.proj i : Cliques.Bits g →ₗ[𝔽₂] 𝔽₂)
    refine (gainBalancingAtLargeCliqueModel_aux_mem x v).mpr ⟨a.comp (LinearMap.snd _ _ _),fun e ↦ ?_⟩
    have eq := congrArg (fun z : P ↦ z.val e) (b.sum_repr w)
    simpa only [a,LinearMap.comp_apply,LinearMap.snd_apply,LinearMap.sum_apply,
      LinearMap.smul_apply, LinearMap.proj_apply, x,η,Submodule.coe_sum,Submodule.coe_smul_of_tower,
      Finset.sum_apply,Pi.smul_apply,w] using eq.symm
  have snd (z : E → 𝔽₂) (hz : z ∈ Binary.dual V) : (combination x z).2 = 0 := by
    funext i
    have eval := gainBalancingAtLargeCliqueModel_aux_eval x ((LinearMap.proj i).comp (LinearMap.snd _ _ _)) z
    exact eval.trans (Binary.mem_dual.mp hz _ (b i).property.2)
  have vanish : Binary.dual V ⊓ Binary.dual Y ≤ Binary.dual V ⊓ LinearMap.ker (combination x) := by
    rintro z ⟨hv,hy⟩
    refine ⟨hv,LinearMap.mem_ker.mpr (Prod.ext ?_ (snd z hv))⟩
    change z ∈ Binary.dual Y at hy
    rw [old,gainBalancingAtLargeCliqueModel_aux_dual] at hy
    have van := LinearMap.mem_ker.mp hy
    change (combination x z).1 = 0
    simpa only [combination,LinearMap.sum_apply,LinearMap.smulRight_apply,Prod.fst_sum,Prod.smul_fst,x]
      using van
  refine ⟨g,η,size,K,?_,?_,?_,gainBalancingAtLargeCliqueModel_aux_mod x V included⟩
  · have h := Submodule.finrank_mono vanish
    have m := Binary.finrank_map_add_finrank_inf_ker (Binary.dual V) (combination x)
    have d := Binary.finrank_dual_inf_dual V Y
    have r := Binary.finrank_add_finrank_dual V
    unfold dist at low
    have bound : finrank 𝔽₂ ((Binary.dual V).map (combination x)) ≤ t := by omega
    exact bound
  · rintro _ ⟨z,_,rfl⟩
    rw [combination,LinearMap.sum_apply]
    exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨i,rfl⟩)
  rintro a ⟨z,hz,eq⟩
  exact (congrArg Prod.snd eq.symm).trans (snd z hz)

private def gainBalancingAtLargeCliqueModel_aux_cut (y : E → W) (A : Set E) : Prop :=
  ∀ S : Finset E, ∑ e ∈ S, y e = 0 → ∑ e ∈ S with e ∈ A, y e = 0

private theorem gainBalancingAtLargeCliqueModel_aux_partition (y : E → W) :
    ∃ (C : Type) (_ : Fintype C) (p : E → C),
      Surjective p ∧ (∀ i, gainBalancingAtLargeCliqueModel_aux_cut y {e | p e = i}) ∧
      ∀ A, gainBalancingAtLargeCliqueModel_aux_cut y A → ∀ e ∈ A, ∀ f, p f = p e → f ∈ A := by
  let T := LinearMap.ker (combination y)
  have value (x : E → 𝔽₂) :
      combination y x = ∑ i with x i ≠ 0, y i := by
    rw [combination,LinearMap.sum_apply,Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro i _
    rcases (show x i = 0 ∨ x i = 1 from (by decide : ∀ a : 𝔽₂, a = 0 ∨ a = 1) _) with h|h <;>
      simp [h]
  have closed (A : Set E) : Clique.ClosedOn T A → gainBalancingAtLargeCliqueModel_aux_cut y A := by
    intro h S hS
    let x := (S : Set E).indicator (1 : E → 𝔽₂)
    have hx : x ∈ T := by
      rw [LinearMap.mem_ker,value]
      simpa [x,Set.indicator] using hS
    have ha := LinearMap.mem_ker.mp (h x hx)
    rw [value] at ha
    have eq : Finset.univ.filter (fun i ↦ A.indicator x i ≠ 0) = S.filter (· ∈ A) := by
      ext i
      by_cases hi : i ∈ A <;> simp [Set.indicator,x,hi]
    rwa [eq] at ha
  obtain ⟨t,_,part⟩ := Clique.splitComponents T
  let p := Set.rangeFactorization t
  refine ⟨Set.range t,inferInstance,p,Set.rangeFactorization_surjective,?_,?_⟩
  · rintro ⟨_,e,rfl⟩
    rw [show {i | p i = (⟨t e,e,rfl⟩ : Set.range t)} = t ⁻¹' {t e} by
      ext i
      exact Subtype.ext_iff]
    exact closed _ (part e).2.1
  intro A h e he f eq
  let B := t ⁻¹' {t e}
  have stable : Clique.ClosedOn T (B ∩ A) := by
    intro x hx
    have hz := LinearMap.mem_ker.mp ((part e).2.1 x hx)
    rw [value] at hz
    rw [LinearMap.mem_ker,value]
    have test : Finset.univ.filter (fun i ↦ (B ∩ A).indicator x i ≠ 0) =
        (Finset.univ.filter (fun i ↦ B.indicator x i ≠ 0)).filter (· ∈ A) := by
      ext i
      by_cases hi : i ∈ A <;> simp [hi,Set.indicator]
    rw [test]
    exact h _ hz
  have same := (part e).2.2 _ Set.inter_subset_left ⟨e,rfl,he⟩ stable
  have hf : f ∈ B := congrArg Subtype.val eq
  exact (show f ∈ B ∩ A from same.symm ▸ hf).2

private theorem gainBalancingAtLargeCliqueModel_aux_refine (F : Frame E Θ) :
    ∃ Z : Frame E Θ, Z.Refines F ∧ Z.Connected := by
  obtain ⟨C,inst,p,onto,cut,atom⟩ := gainBalancingAtLargeCliqueModel_aux_partition F.priv
  have finer (e f : E) (eq : p f = p e) : F.F.cell f = F.F.cell e := by
    let A := {i | F.F.cell i = F.F.cell e}
    have stable : gainBalancingAtLargeCliqueModel_aux_cut F.priv A := by
      intro S hz
      funext j
      rw [Finset.sum_apply,Finset.sum_filter]
      by_cases h : j = F.F.cell e
      · have hzero := congrFun hz j
        rw [Finset.sum_apply] at hzero
        refine Eq.trans (Finset.sum_congr rfl ?_) hzero
        intro i _
        split
        · rfl
        · exact (F.F.privatePart i j (by subst j; assumption)).symm
      rw [Pi.zero_apply]
      apply Finset.sum_eq_zero
      intro i _
      split
      next m => exact F.F.privatePart i j (fun a ↦ h (a.symm.trans m))
      rfl
    exact atom A stable e rfl f eq
  let D := ∀ c, Cliques.Bits (F.F.dim c)
  let d := finrank 𝔽₂ D
  let b : D ≃ₗ[𝔽₂] Cliques.Bits d := (Module.finBasis 𝔽₂ D).equivFun
  let y (e : E) (i : C) := if p e = i then b (F.priv e) else 0
  have sums (S : Finset E) (i : C) :
      (∑ e ∈ S, y e) i = b (∑ e ∈ S with p e = i, F.priv e) := by
    rw [Finset.sum_apply,map_sum,Finset.sum_filter]
  have same (S : Finset E) : (∑ e ∈ S, y e) = 0 ↔ (∑ e ∈ S, F.priv e) = 0 := by
    constructor
    · intro h
      rw [← Finset.sum_fiberwise S p]
      refine Finset.sum_eq_zero fun i _ ↦ b.injective ?_
      rw [← sums,h,map_zero,Pi.zero_apply]
    intro h
    funext i
    have hz : (∑ e ∈ S with p e = i, F.priv e) = 0 := cut i S h
    rw [sums,hz,map_zero,Pi.zero_apply]
  let G : GraphicFrame E Θ C := {
    cell := p
    onto := onto
    dim := fun _ ↦ d
    column := fun e ↦ ((F.F.column e).1,y e)
    even := F.F.even
    privatePart := fun e i ne ↦ ite_eq_right ne }
  have small : G.SmallCells := by
    intro i
    obtain ⟨e,rfl⟩ := onto i
    obtain ⟨T,sz,ok⟩ := F.small (F.F.cell e)
    refine ⟨T,sz,fun S h zero ↦ ?_⟩
    rw [Prod.fst_sum]
    rw [Prod.snd_sum] at zero
    have val := ok S (fun f hf ↦ finer e f (h f hf))
      (by rw [Prod.snd_sum]; exact (same S).mp zero)
    rw [Prod.fst_sum] at val
    exact val
  let Z : Frame E Θ := ⟨C,G,small⟩
  refine ⟨Z,⟨fun e f h ↦ finer f e h,fun e ↦ rfl,same⟩,?_⟩
  intro i A ha hb
  obtain ⟨e,he,hpe⟩ := ha
  obtain ⟨f,hf,hpf⟩ := hb
  by_contra! fail
  let B := {w | p w = i} ∩ A
  have stable : gainBalancingAtLargeCliqueModel_aux_cut F.priv B := by
    intro S h
    let T := S.filter (fun w ↦ p w = i)
    have dep : Dependency Z.F.cell Z.priv i T :=
      ⟨fun _ hw ↦ (Finset.mem_filter.mp hw).2,(same T).mpr (cut i S h)⟩
    have vanish := (same (T.filter (· ∈ A))).mp (fail T dep)
    simpa only [T,Finset.filter_filter,B,Set.mem_inter_iff,Set.mem_ofPred_eq] using vanish
  exact hf (atom B stable e ⟨hpe,he⟩ f (hpf.trans hpe.symm)).2

private theorem gainBalancingAtLargeCliqueModel_aux_relations (F Z : Frame E Θ) (refine : Z.Refines F)
    (Y : BinarySpace E) (rep : F.F.Represents Y) : Z.F.Represents Y := by
  have value {W : Type} [AddCommGroup W] [Module 𝔽₂ W] (x : E → W) (z : E → 𝔽₂) :
      combination x z = ∑ i with z i ≠ 0, x i := by
    rw [combination,LinearMap.sum_apply,Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro i _
    rcases (show z i = 0 ∨ z i = 1 from (by decide : ∀ a : 𝔽₂, a = 0 ∨ a = 1) _) with h|h <;>
      simp [h]
  have eq : gainBalancingAtLargeCliqueModel_aux_rows Z.F.column = gainBalancingAtLargeCliqueModel_aux_rows F.F.column := by
    rw [← Binary.dual_dual (gainBalancingAtLargeCliqueModel_aux_rows Z.F.column), ← Binary.dual_dual (gainBalancingAtLargeCliqueModel_aux_rows F.F.column),
      gainBalancingAtLargeCliqueModel_aux_dual, gainBalancingAtLargeCliqueModel_aux_dual]
    congr 1
    ext z
    rw [LinearMap.mem_ker,LinearMap.mem_ker,value,value,
      Prod.ext_iff,Prod.ext_iff,Prod.fst_sum,Prod.fst_sum,Prod.snd_sum,Prod.snd_sum]
    exact and_congr (by simp only [refine.2.1,Prod.fst_zero]) (refine.2.2 _)
  intro y
  rw [rep,← gainBalancingAtLargeCliqueModel_aux_mem,← gainBalancingAtLargeCliqueModel_aux_mem,eq]

private theorem gainBalancingAtLargeCliqueModel_aux_few (F Z : Frame E Θ) (refine : Z.Refines F)
    (Q : Set E) (c : ℕ) (few : F.FewPerCell Q c) : Z.FewPerCell Q c := by
  intro i
  obtain ⟨e,rfl⟩ := Z.F.onto i
  exact (Set.ncard_le_ncard (show {f | f ∈ Q ∧ Z.F.cell f = Z.F.cell e} ⊆
      {f | f ∈ Q ∧ F.F.cell f = F.F.cell e} from
    fun f h ↦ ⟨h.1,refine.1 _ _ h.2⟩)).trans (few _)

private theorem gainBalancingAtLargeCliqueModel_aux_ramsey {C : Type} [Fintype C] [Nonempty C] {n s r : ℕ}
    (color : Clique.Edge n → C) (hc : Fintype.card C ≤ r)
    (size : (r+1)^(r*s) ≤ n) :
    ∃ (a : Fin s ↪o Fin n) (c : C), ∀ e, color (Clique.onEdges a e) = c := by
  let paint (i j : Fin n) := if h : i < j then color ⟨(i,j),h⟩ else Classical.arbitrary C
  obtain ⟨g,b,mono,_,col⟩ := layersAndPacking_aux_thin paint (r*s) Finset.univ (by
    rw [Finset.card_univ,Fintype.card_fin]
    exact (Nat.pow_le_pow_left (Nat.succ_le_succ hc) _).trans size)
  obtain ⟨c,a,h⟩ := layersAndPacking_aux_select (m := s) Finset.univ b (by
    rw [Finset.card_univ,Fintype.card_fin]
    exact Nat.mul_le_mul_right _ hc)
  refine ⟨a.trans (OrderEmbedding.ofStrictMono g mono),c,fun e ↦ ?_⟩
  have v := (col _ _ (a.strictMono e.property)).trans (h _).2
  rw [show paint _ _ = _ from dite_eq_left (mono (a.strictMono e.property))] at v
  exact v

open Shared.Block

private theorem gainBalancingAtLargeCliqueModel_aux_colors (V U : BinarySpace E) (P : Set E) {n s t : ℕ}
    (q : Clique.Edge n → E) (spec : Clique.Specified V q P) (incl : V ≤ U)
    (close : Binary.distance V U ≤ t) (size : (2^t+1)^(2^t*s) ≤ n) :
    ∃ a : Fin s ↪o Fin n, ∀ x ∈ center U P, ∃ (b : Fin s → 𝔽₂) (c : 𝔽₂),
      ∀ e, x (q (Clique.onEdges a e)) = b e.val.1 + b e.val.2 + c := by
  let A := center V P
  let B := center U P
  have sub : A ≤ B := inf_le_inf incl le_rfl
  have dist : Binary.distance A B ≤ t := (Binary.distance_inf_le V U _).trans close
  obtain ⟨T,ht⟩ := A.exists_isCompl
  let D := T ⊓ B
  have sup : A ⊔ D = B := by
    rw [← sup_inf_assoc_of_le T sub,ht.sup_eq_top,top_inf_eq]
  have inf : A ⊓ D = ⊥ := by
    rw [show D = T ⊓ B from rfl,← inf_assoc,ht.inf_eq_bot,bot_inf_eq]
  let d := finrank 𝔽₂ D
  have bound : d ≤ t := by
    have h := Submodule.finrank_sup_add_finrank_inf_eq A D
    rw [sup,inf,finrank_bot] at h
    rw [Binary.distance_of_le sub] at dist
    unfold d
    omega
  let b := Module.finBasis 𝔽₂ D
  let color (e : Clique.Edge n) (i : Fin d) := (b i).val (q e)
  obtain ⟨a,c,flat⟩ := gainBalancingAtLargeCliqueModel_aux_ramsey color (by
    simp only [Fintype.card_fun,Fintype.card_fin,ZMod.card]
    exact Nat.pow_le_pow_right (by decide) bound) size
  refine ⟨a,fun x hx ↦ ?_⟩
  obtain ⟨v,hv,w,hw,rfl⟩ := Submodule.mem_sup.mp (sup.ge hx)
  obtain ⟨hv,zero⟩ := Wing.mem_center_iff.mp hv
  obtain ⟨z,hz⟩ := ((gainBalancingAtLargeCliqueModel_aux_reading _ _ _).mp spec.2.2 (v ∘ q)).mp ⟨v,hv,zero,fun _ ↦ rfl⟩
  let u : D := ⟨w,hw⟩
  refine ⟨z ∘ a,∑ i : Fin d, b.repr u i • c i,fun e ↦ ?_⟩
  rw [Pi.add_apply]
  refine congrArg₂ (· + ·) (hz (Clique.onEdges a e)) ?_
  have eq := congrArg (fun y : D ↦ y.val (q (Clique.onEdges a e))) (b.sum_repr u)
  rw [← flat e]
  simpa only [color,Submodule.coe_sum,Submodule.coe_smul_of_tower,Finset.sum_apply,
    Pi.smul_apply,u] using eq.symm

/- Three edges on the reserved vertices kill the constant on the other edges. -/
omit [Fintype E] in
private theorem gainBalancingAtLargeCliqueModel_aux_triangle (V U : BinarySpace E) (P : Set E) {s : ℕ}
    (q : Clique.Edge (s+3) → E) (spec : Clique.Specified V q P) (incl : V ≤ U)
    (flat : ∀ x ∈ center U P, ∃ (b : Fin (s+3) → 𝔽₂) (c : 𝔽₂),
      ∀ e, x (q e) = b e.val.1 + b e.val.2 + c) :
    ∃ R ⊆ Set.range q, R.ncard = 3 ∧ ∃ p : Clique.Edge s → E,
      Set.range p ⊆ Set.range q \ R ∧ Clique.Specified U p (P ∪ R) := by
  let a := Fin.castAddOrderEmb (n := s) 3
  let i : Fin (s+3) := ⟨s,by omega⟩
  let j : Fin (s+3) := ⟨s+1,by omega⟩
  let k : Fin (s+3) := ⟨s+2,by omega⟩
  have ij : i < j := Nat.lt_succ_self s
  have jk : j < k := Nat.lt_succ_self _
  let e : Clique.Edge (s+3) := ⟨(i,j),ij⟩
  let f : Clique.Edge (s+3) := ⟨(j,k),jk⟩
  let g : Clique.Edge (s+3) := ⟨(i,k),ij.trans jk⟩
  let R : Set E := {q e,q f,q g}
  have notin (p : Fin (s+3)) (hp : i ≤ p) : ¬ ∃ u, a u = p := by
    rintro ⟨u,rfl⟩
    exact u.isLt.not_ge hp
  have left (x : Clique.Edge s) (y : Clique.Edge (s+3)) (hy : i ≤ y.val.1) :
      q (Clique.onEdges a x) ≠ q y := by
    intro eq
    exact notin _ hy ⟨x.val.1,congrArg (fun z ↦ z.val.1) (spec.1 eq)⟩
  have off (x : Clique.Edge s) : q (Clique.onEdges a x) ∉ R := by
    simp only [R,Set.mem_insert_iff,Set.mem_insert_iff,Set.mem_singleton_iff]
    exact not_or.mpr ⟨left _ _ le_rfl,not_or.mpr ⟨left _ _ ij.le,left _ _ le_rfl⟩⟩
  refine ⟨R,Set.insert_subset ⟨e,rfl⟩ (Set.insert_subset ⟨f,rfl⟩
    (Set.singleton_subset_iff.mpr ⟨g,rfl⟩)),Set.ncard_eq_three.mpr ⟨_,_,_,?_,?_,?_,rfl⟩,
    q ∘ Clique.onEdges a,?_,spec.1.comp (Clique.onEdges_injective a),?_,(gainBalancingAtLargeCliqueModel_aux_reading _ _ _).mpr ?_⟩
  · exact fun h ↦ ij.ne (congrArg (fun z ↦ z.val.1) (spec.1 h))
  · exact fun h ↦ jk.ne (congrArg (fun z ↦ z.val.2) (spec.1 h))
  · exact fun h ↦ ij.ne' (congrArg (fun z ↦ z.val.1) (spec.1 h))
  · rintro _ ⟨x,rfl⟩
    exact ⟨⟨_,rfl⟩,off x⟩
  · apply Set.disjoint_left.mpr
    rintro _ ⟨x,rfl⟩ (h|h)
    · exact Set.disjoint_left.mp spec.2.1 ⟨_,rfl⟩ h
    · exact off x h
  intro y
  constructor
  · rintro ⟨x,hx,hp,h⟩
    obtain ⟨b,c,hb⟩ := flat x (Wing.mem_center_iff.mpr ⟨hx,fun u hu ↦ hp u (.inl hu)⟩)
    have zero (r) (hr : q r ∈ R) := (hb r).symm.trans (hp _ (.inr hr))
    have h₁ : b i + b j + c = 0 := zero e (by simp [R])
    have h₂ : b j + b k + c = 0 := zero f (by simp [R])
    have h₃ : b i + b k + c = 0 := zero g (by simp [R])
    have hc : c = 0 := (by decide : ∀ u v w d : 𝔽₂, u + v + d = 0 → v + w + d = 0 →
      u + w + d = 0 → d = 0) _ _ _ _ h₁ h₂ h₃
    subst c
    exact ⟨b ∘ a,fun r ↦ (h r).trans ((hb (Clique.onEdges a r)).trans (add_zero _))⟩
  rintro ⟨z,hz⟩
  let b := extend a z 0
  have zero (p) (hp : i ≤ p) : b p = 0 := extend_apply' _ _ _ (notin _ hp)
  obtain ⟨x,hx,hp,h⟩ := ((gainBalancingAtLargeCliqueModel_aux_reading _ _ _).mp spec.2.2
    (fun r ↦ b r.val.1 + b r.val.2)).mpr ⟨b,fun _ ↦ rfl⟩
  refine ⟨x,incl hx,?_,fun r ↦ ?_⟩
  · rintro u (hu | hu)
    · exact hp u hu
    simp only [R,Set.mem_insert_iff,Set.mem_singleton_iff] at hu
    rcases hu with rfl|rfl|rfl <;>
      simp only [← h,e,f,g,zero _ le_rfl,zero _ ij.le,zero _ (ij.trans jk).le,add_zero]
  rw [hz,comp_apply,← h]
  exact congrArg₂ (· + ·) (a.injective.extend_apply z 0 _).symm
    (a.injective.extend_apply z 0 _).symm

/-- A prescribed number of marked edges in distinct cells survives in the frame. -/
private theorem gainBalancingAtLargeCliqueModel_aux_survive (t c s : ℕ) :
    ∃ N, ∀ {E Θ : Type} [Fintype E] [Fintype Θ] {n : ℕ}
      (F : Frame E Θ) (V Y : BinarySpace E) (P Q : Set E), N ≤ n → dist V Y ≤ t →
      CliqueAfter V P Q n → F.FewPerCell Q c →
      ∃ R ⊆ Q, R.ncard = 3 ∧ ∃ q : Clique.Edge s → E,
        Set.range q ⊆ Q \ R ∧ Clique.Specified Y q (P ∪ R) ∧ Injective (F.F.cell ∘ q) := by
  obtain ⟨m,thin⟩ := Clique.markedSurvival s c t
  refine ⟨(2^t+1)^(2^t*(m+3)),?_⟩
  rintro E Θ _ _ n F V Y P Q hn hd ⟨dis,lab,read⟩ few
  let p : Clique.Edge n → E := Subtype.val ∘ lab
  have sub : Set.range p ⊆ Q := by
    rintro _ ⟨e,rfl⟩
    exact (lab e).property
  have spec : Clique.Specified V p P :=
    ⟨Subtype.val_injective.comp lab.injective,dis.symm.mono_left sub,(gainBalancingAtLargeCliqueModel_aux_reading _ _ _).mpr read⟩
  let U := V ⊔ Y
  have ranks := Submodule.finrank_sup_add_finrank_inf_eq V Y
  change finrank 𝔽₂ U + _ = _ at ranks
  unfold dist at hd
  have low : Binary.distance V U ≤ t := by
    rw [Binary.distance_of_le (show V ≤ U from le_sup_left)]
    omega
  have close : Binary.distance U Y ≤ t := by
    rw [Binary.distance_comm,Binary.distance_of_le (show Y ≤ U from le_sup_right)]
    omega
  obtain ⟨a,ha⟩ := gainBalancingAtLargeCliqueModel_aux_colors V U P p spec le_sup_left low hn
  obtain ⟨R,pins,three,q,inc,visible⟩ :=
    gainBalancingAtLargeCliqueModel_aux_triangle V U P _ (spec.thin a) le_sup_left ha
  have small : Set.range (p ∘ Clique.onEdges a) ⊆ Q :=
    (Set.range_comp_subset_range _ _).trans sub
  have source : Set.range q ⊆ Q \ R := inc.trans (Set.sdiff_subset_sdiff_left small)
  have marked : Pair.Marked F.F.cell (Set.range q) c := by
    intro i
    rw [Nat.card_coe_set_eq]
    exact (Set.ncard_le_ncard (show Set.range q ∩ F.F.cell ⁻¹' {i} ⊆
      {e | e ∈ Q ∧ F.F.cell e = i} from fun e h ↦ ⟨(source h.1).1,h.2⟩)).trans (few i)
  obtain ⟨b,showing,distinct⟩ := thin m le_rfl U Y q _ _ visible le_sup_right close marked
  exact ⟨R,pins.trans small,three,_,(Set.range_comp_subset_range _ _).trans source,showing,distinct⟩

private theorem gainBalancingAtLargeCliqueModel_aux_readEdge (F : Frame E Θ) (P : Set E) (e : E) (w : E → 𝔽₂)
    (hw : Clique.LocalWord (gainBalancingAtLargeCliqueModel_aux_domain F) P F.F.cell e w) :
    (gainBalancingAtLargeCliqueModel_aux_public F w,0) - F.F.column e ∈ Submodule.span 𝔽₂ (F.F.column '' P) := by
  have span := lin_columns (combination F.F.column) P
  simp only [combination_single,lin] at span
  rw [span]
  refine ⟨w - Pi.single e 1,mem_only.mpr ?_,?_⟩
  · intro i hi
    by_cases h : i = e
    · subst i
      exact (hi (by simp [hw.2.1])).elim
    have nz : w i ≠ 0 := fun he ↦ hi (by simp [he,h])
    exact (Set.mem_insert_iff.mp (hw.2.2 nz).1).resolve_left h
  · rw [map_sub,combination_single]
    exact congrArg (· - F.F.column e) (Prod.ext rfl (LinearMap.mem_ker.mp hw.1))

open Shared.Signed
open Shared.Clique.Branches in
private theorem gainBalancingAtLargeCliqueModel_aux_classModel (F : Frame E Θ) (Y : BinarySpace E) (rep : F.F.Represents Y)
    {s : ℕ} (hs : 5 ≤ s) (P Q : Set E) (q : Clique.Edge s → E)
    (sub : Set.range q ⊆ Q) (spec : Clique.Specified Y q P) (distinct : Injective (F.F.cell ∘ q)) :
    ∃ M : CliqueModel F.adjacency s, F.Pinned P Q ∅ M ∧
      ∀ i u v, Sum.inl u ∈ M.branch i → F.SamePin P u v → Sum.inl v ∈ M.branch i := by
  obtain ⟨eq,cells⟩ := gainBalancingAtLargeCliqueModel_aux_cells Y F rep
  obtain ⟨p,r,model⟩ := Clique.pinModel _ _ _ _ _ _ _ hs eq cells spec distinct
  have : Nonempty Θ := ⟨r ⟨0,by omega⟩⟩
  let T := Clique.boundary (gainBalancingAtLargeCliqueModel_aux_domain F) F.F.cell (gainBalancingAtLargeCliqueModel_aux_public F)
  have hT : T = F.T := gainBalancingAtLargeCliqueModel_aux_boundary F
  have size : ∀ c, (T c).ncard ≤ 3 := hT.symm ▸ gainBalancingAtLargeCliqueModel_aux_small F
  let L := branch T p (p ∘ r) (F.F.cell ∘ q)
  have full : Signed.Full (Clique.stars F.T) L := by
    rw [← hT]
    refine ⟨fun i ↦ ⟨.inl (r i),rfl⟩,apart size model.sep model.labels,
      connected model.classes r (F.F.cell ∘ q),?_⟩
    intro i j ne
    rcases lt_or_gt_of_ne ne with lt|gt
    · exact ⟨0,cross model size ⟨(i,j),lt⟩⟩
    obtain ⟨x,hx,y,hy,edge⟩ := cross model size ⟨(j,i),gt⟩
    exact ⟨0,y,hy,x,hx,(Clique.stars T).symm edge⟩
  have owner (i c) (h : Sum.inr c ∈ L i) : ∃ x ∈ F.T c, Sum.inl x ∈ L i := by
    rw [← hT]
    exact Own.hit (show Own T p (p ∘ r) (F.F.cell ∘ q) i c from h)
  obtain ⟨M,align⟩ := gainBalancingAtLargeCliqueModel_aux_suppress F.T (gainBalancingAtLargeCliqueModel_aux_small F) L full owner
  have cls (i x) : Sum.inl x ∈ M.branch i ↔ p x = p (r i) := align i x
  have same (x y) : F.SamePin P x y ↔ p x = p y :=
    ((model.classes.same x y).trans (gainBalancingAtLargeCliqueModel_aux_pinTrace F P _)).symm
  let lab : CliqueEdge s ↪ ↥Q :=
    ⟨fun e ↦ ⟨q e,sub ⟨e,rfl⟩⟩,fun _ _ h ↦ spec.1 (congrArg Subtype.val h)⟩
  refine ⟨M,⟨fun i ↦ ⟨r i,(cls _ _).mpr rfl⟩,?_,fun _ _ _ _ h ↦ h.elim,lab,?_⟩,?_⟩
  · intro i j u v hu hv
    rw [same,(cls _ _).mp hu,(cls _ _).mp hv]
    exact model.sep.eq_iff
  · intro e u v hu hv
    obtain ⟨w,a,b,localWord,reading,pa,pb⟩ := model.pairs e
    have first := (same u a).mpr (((cls _ _).mp hu).trans pa.symm)
    have last := (same b v).mpr (pb.trans ((cls _ _).mp hv).symm)
    have mid := gainBalancingAtLargeCliqueModel_aux_readEdge F P _ _ localWord
    rw [reading] at mid
    let S := Submodule.span 𝔽₂ (F.F.column '' P)
    have h := S.add_mem (S.add_mem first mid) last
    rw [← add_sub_assoc, sub_add_eq_add_sub] at h
    have identity : ((pair u a,0) : F.Ambient) + (Relations.pair a b,0) + (pair b v,0) =
        (pair u v,0) := by
      apply Prod.ext
      · change Relations.pair u a + Relations.pair a b + Relations.pair b v = Relations.pair u v
        rw [Clique.Pins.chain,Clique.Pins.chain]
      simp
    rw [identity] at h
    exact h
  · intro i u v hu h
    exact (cls _ _).mpr (((same _ _).mp h).symm.trans ((cls _ _).mp hu))

omit [Fintype E] in
private theorem gainBalancingAtLargeCliqueModel_aux_prune (F : Frame E Θ) {s m : ℕ} (P Q : Set E)
    (M : CliqueModel F.adjacency s) (pins : F.Pinned P Q ∅ M)
    (whole : ∀ i u v, Sum.inl u ∈ M.branch i → F.SamePin P u v → Sum.inl v ∈ M.branch i)
    (X : Set Θ) (large : 5 ≤ m) (size : m + X.ncard ≤ s) :
    F.ModelIn P Q X.ncard m (geelenGerards_aux_core M (Sum.inl '' X)) := by
  obtain ⟨block,a,C,trim⟩ := geelenGerards_aux_trim M (X := Sum.inl '' X) ((by decide : 3 ≤ 5).trans large)
    ((Nat.add_le_add_left Set.ncard_image_le m).trans size)
  obtain ⟨_,same,_,q,read⟩ := pins
  have old (i) : C.branch i ⊆ M.branch (a i) :=
    ((trim i).2.le).trans Set.inter_subset_left
  refine ⟨X,C,le_rfl,block,fun i ↦ ((trim i).2.le).trans Set.inter_subset_right,
    gainBalancingAtLargeCliqueModel_aux_ordinary C large,?_,?_,⟨q ∘ Clique.onEdges a,q.injective.comp (Clique.onEdges_injective a)⟩,?_⟩
  · intro i j u v hu hv
    exact (same _ _ _ _ (old _ hu) (old _ hv)).trans a.injective.eq_iff
  · intro i u hu v hv eq
    exact Set.disjoint_left.mp (trim i).1 (whole _ _ _ (old i hu) eq) ⟨v,hv,rfl⟩
  exact fun e u v hu hv ↦ read (Clique.onEdges a e) u v (old _ hu) (old _ hv)

private theorem gainBalancingAtLargeCliqueModel_aux_easy {k t : ℕ} (le : t ≤ f k) : gainBalancingAtLargeCliqueModel_aux_bound k t 0 := by
  intro E Θ _ _ g s F V η M _ _ _ hg _
  exact ⟨∅,by simp,⊤,0,by simp [hg.trans le],fun _ _ ↦ Submodule.mem_top⟩

private theorem gainBalancingAtLargeCliqueModel_aux_sequence {k t c d : ℕ} (small : gainBalancingAtLargeCliqueModel_aux_bound k t d)
    {E Θ : ℕ → Type} [∀ i, Fintype (E i)] [∀ i, Fintype (Θ i)]
    (V Y : ∀ i, BinarySpace (E i)) (F : ∀ i, Frame (E i) (Θ i))
    (P Q : ∀ i, Set (E i)) (n g : ℕ → ℕ) (η : ∀ i, E i → Cliques.Bits (g i))
    (hl : ∀ i, layers (V i) ≤ k) (hY : ∀ i, (F i).F.Represents (Y i))
    (hd : ∀ i, dist (V i) (Y i) ≤ t) (hQ : ∀ i, CliqueAfter (V i) (P i) (Q i) (n i))
    (hn : Tendsto n atTop atTop) (hc : ∀ i, (F i).FewPerCell (Q i) c)
    (conn : ∀ i, (F i).Connected) (size : ∀ i, g i ≤ t)
    (gains : ∀ i, (F i).Gained (V i) (η i) t) :
    ∃ (σ : ℕ → ℕ) (d : ℕ) (m : ℕ → ℕ), StrictMono σ ∧ Tendsto m atTop atTop ∧
      ∀ i, ∃ R ⊆ Q (σ i), R.ncard = 3 ∧ ∃ J,
        (F (σ i)).ModelIn (P (σ i) ∪ R) (Q (σ i) \ R) d (m i) J ∧
        (F (σ i)).Balanced (η (σ i)) J (f k) := by
  have late (m : ℕ) : ∀ᶠ i in atTop, ∃ R ⊆ Q i, R.ncard = 3 ∧ ∃ J,
      (F i).ModelIn (P i ∪ R) (Q i \ R) d (m+5) J ∧ (F i).Balanced (η i) J (f k) := by
    obtain ⟨N,survive⟩ := gainBalancingAtLargeCliqueModel_aux_survive t c (m+5+d)
    filter_upwards [hn.eventually (eventually_ge_atTop N)] with i hi
    obtain ⟨R,pins,three,q,sub,spec,distinct⟩ :=
      survive (F i) (V i) (Y i) (P i) (Q i) hi (hd i) (hQ i) (hc i)
    obtain ⟨M,hM,whole⟩ := gainBalancingAtLargeCliqueModel_aux_classModel (F i) (Y i) (hY i) (by omega) _ _ q sub spec distinct
    obtain ⟨X,cost,balanced⟩ :=
      small (F i) (V i) (η i) M (conn i) (gains i) (hl i) (size i) (by omega)
    obtain ⟨Z,C,le,data⟩ := gainBalancingAtLargeCliqueModel_aux_prune (F i) _ _ M hM whole X (m := m+5) (by omega) (by omega)
    exact ⟨R,pins,three,_,⟨Z,C,le.trans cost,data⟩,balanced⟩
  obtain ⟨σ,mono,ok⟩ := extraction_forall_of_eventually late
  exact ⟨σ,d,fun i ↦ i+5,mono,tendsto_atTop_mono (fun i ↦ Nat.le_add_right i 5) tendsto_id,ok⟩

end

/-- Proposition 7.8 (Gain balancing at a large clique model). Assume layers V ≤ k, dist V Y ≤ t
and growing clique minors on Q with ≤ c elements per cell. On a subsequence, refine to connected
cells and move three elements from Q to P. Gain and hidden dimensions are ≤ t. Deleting ≤ d ordinary
vertices leaves a block with a growing pinned model and shifted traversal gains of rank ≤ f(k). -/
theorem gainBalancingAtLargeCliqueModel (k t c : ℕ) {E Θ : ℕ → Type}
    [∀ i, Fintype (E i)] [∀ i, Fintype (Θ i)] (V Y : ∀ i, BinarySpace (E i))
    (F : ∀ i, Frame (E i) (Θ i)) (P Q : ∀ i, Set (E i)) (n : ℕ → ℕ)
    (hl : ∀ i, layers (V i) ≤ k) (hY : ∀ i, (F i).F.Represents (Y i))
    (hd : ∀ i, dist (V i) (Y i) ≤ t) (hQ : ∀ i, CliqueAfter (V i) (P i) (Q i) (n i))
    (hn : Tendsto n atTop atTop) (hc : ∀ i, (F i).FewPerCell (Q i) c) :
    ∃ (σ : ℕ → ℕ) (d : ℕ) (m : ℕ → ℕ), StrictMono σ ∧ Tendsto m atTop atTop ∧
      ∀ i, (F (σ i)).GainBalancing (V (σ i)) (P (σ i)) (Q (σ i)) k t d (m i) := by
  choose Z refineCells connected using fun i ↦ gainBalancingAtLargeCliqueModel_aux_refine (F i)
  have rep := fun i ↦ gainBalancingAtLargeCliqueModel_aux_relations (F i) (Z i)
    (refineCells i) (Y i) (hY i)
  have few := fun i ↦ gainBalancingAtLargeCliqueModel_aux_few (F i) (Z i)
    (refineCells i) (Q i) c (hc i)
  choose g η size gained using fun i ↦
    gainBalancingAtLargeCliqueModel_aux_gains (Z i) (Y i) (V i) (rep i) (hd i)
  suffices ∃ (σ : ℕ → ℕ) (d : ℕ) (m : ℕ → ℕ), StrictMono σ ∧ Tendsto m atTop atTop ∧
      ∀ i, ∃ R ⊆ Q (σ i), R.ncard = 3 ∧ ∃ J,
        (Z (σ i)).ModelIn (P (σ i) ∪ R) (Q (σ i) \ R) d (m i) J ∧
        (Z (σ i)).Balanced (η (σ i)) J (f k) by
    obtain ⟨σ,d,m,mono,large,blocks⟩ := this
    refine ⟨σ,d,m,mono,large,fun i ↦ ?_⟩
    obtain ⟨R,sub,three,J,pinned,bal⟩ := blocks i
    exact ⟨Z _,R,refineCells _,connected _,sub,three,g _,η _,J,size _,gained _,pinned,bal⟩
  suffices ∃ d, gainBalancingAtLargeCliqueModel_aux_bound k t d by
    obtain ⟨_,bound⟩ := this
    exact gainBalancingAtLargeCliqueModel_aux_sequence bound V Y Z P Q n g η hl rep hd hQ hn few connected size gained
  by_cases small : t ≤ f k
  · exact ⟨_,gainBalancingAtLargeCliqueModel_aux_easy small⟩
  obtain ⟨b,hb,bound⟩ := gainBalancingAtLargeCliqueModel_aux_boundRank k t
  exact gainBalancingAtLargeCliqueModel_aux_fromDimension hb bound

end GroupOptimization.DeltaModularIP
end
