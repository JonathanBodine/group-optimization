import GeneralDeltaChallenges.AstraRegularFano
import GeneralDeltaIP.AstraRegular.Basic
import GeneralDeltaIP.Paper3.TutteTiny
import GeneralDeltaIP.Paper3.CliqueDistance
import GeneralDeltaIP.GridRead.Results
import GeneralDeltaIP.GridOpp.Dual
import GeneralDeltaIP.CliqueFano.Results
import GeneralDeltaIP.Cost.Cut

/-! # Classifying the seven-element obstructions

In rank at most three a missing nonzero column can be moved to the
all-ones vector. Every remaining column then has weight at most two.
Duality and the bounded obstruction theorem finish the classification.
-/

noncomputable section
set_option autoImplicit false

namespace GroupOptimization.GeneralDeltaIP.Astra.Regular

open Binary Relations Function Matrix Module Replication Paper.S3
open scoped Classical

theorem card_point : Fintype.card Point = 7 := by
  change Fintype.card ↥(({0} : Set (Fin 3 → ZMod 2))ᶜ) = 7
  rw [← Nat.card_eq_fintype_card,Nat.card_coe_set_eq,Set.ncard_compl]
  simp [Nat.card_eq_fintype_card,ZMod.card]

theorem fano_bad : ¬ Regular fano := by
  let a : Point := ⟨![1,0,0],by decide⟩
  let b : Point := ⟨![0,1,0],by decide⟩
  let c : Point := ⟨![0,0,1],by decide⟩
  let p : Point := ⟨![1,1,0],by decide⟩
  let q : Point := ⟨![0,1,1],by decide⟩
  let r : Point := ⟨![1,0,1],by decide⟩
  let z : Point := ⟨![1,1,1],by decide⟩
  apply Clique.fano fano a b c p q r z
  · intro u v w
    refine ⟨_,⟨![u,v,w],rfl⟩,?_⟩
    simp [evalPlane,a,b,c,dotProduct,Fin.sum_univ_succ]
  rintro _ ⟨x,rfl⟩
  simp [evalPlane,a,b,c,p,q,r,z,dotProduct,Fin.sum_univ_succ,add_assoc]

namespace Seven

variable {E : Type} [Fintype E] {U : Space E} {r : ℕ}

theorem present (rank : finrank (ZMod 2) U = r) :
    ∃ A : Matrix (Fin r) E (ZMod 2), Clique.Shows U A := by
  let B := (finBasis (ZMod 2) U).reindex (finCongr rank)
  let A : Matrix (Fin r) E (ZMod 2) := Matrix.of fun i j ↦ (B i).val j
  refine ⟨A,fun z ↦ ⟨fun hz ↦ ?_,?_⟩⟩
  · let v : U := ⟨z,hz⟩
    refine ⟨fun i ↦ B.repr v i,fun j ↦ ?_⟩
    have he := congrArg U.subtype (B.sum_repr v)
    rw [map_sum] at he
    have hi := congrFun he j
    simpa [A,dotProduct,Finset.sum_apply,v] using hi.symm
  rintro ⟨u,eq⟩
  have he : z = ∑ i, u i • (B i).val := by
    funext j
    rw [eq]
    simp [A,dotProduct,Finset.sum_apply]
  rw [he]
  exact U.sum_mem fun i _ ↦ U.smul_mem _ (B i).property

private theorem full_support {x : Bits (Fin r)} (rank : r ≤ 3)
    (high : 2 < (support x).ncard) : x = 1 := by
  have full : support x = Set.univ :=
    Set.eq_of_subset_of_ncard_le (Set.subset_univ _) (by
      rw [Set.ncard_univ,Nat.card_eq_fintype_card,Fintype.card_fin]; omega)
  funext i
  exact (by decide : ∀ a : ZMod 2, a ≠ 0 → a = 1) _ (show i ∈ support x by simp [full])

private theorem light {A : Matrix (Fin r) E (ZMod 2)} (shows : Clique.Shows U A)
    (low : r ≤ 2) : Regular U := by
  apply regular_dual_iff.mp
  rw [Kp.dual_eq_kernel shows]
  apply Pair.graphicKernel
  intro e
  rw [mulVecLin_apply,mulVec_single_one,Nat.card_coe_set_eq]
  have := Set.ncard_le_ncard (Set.subset_univ (support (A.col e)))
  rw [Set.ncard_univ,Nat.card_eq_fintype_card,Fintype.card_fin] at this
  exact this.trans low

/-- An involution carrying the missing vector to the all-ones vector. -/
private theorem missing {A : Matrix (Fin 3) E (ZMod 2)} (shows : Clique.Shows U A)
    (v : Point) (omitV : ∀ j, A.col j ≠ v.val) : Regular U := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp v.property
  have vi := (by decide : ∀ a : ZMod 2, a ≠ 0 → a = 1) _ hi
  let T : Bits (Fin 3) →ₗ[ZMod 2] Bits (Fin 3) :=
    LinearMap.id + (LinearMap.proj i).smulRight (v.val + 1)
  have two : (1 : ZMod 2) + 1 = 0 := by decide
  have twice (x : Bits (Fin 3)) : x + x = 0 := by
    rw [← two_smul (ZMod 2),show (2 : ZMod 2) = 0 by decide,zero_smul]
  have inv (x) : T (T x) = x := by
    change x + x i • (v.val + 1) + (x + x i • (v.val + 1)) i • (v.val + 1) = x
    rw [Pi.add_apply,Pi.smul_apply,Pi.add_apply,vi,Pi.one_apply,two,smul_zero,add_zero,
      add_assoc,twice,add_zero]
  have toOne : T v.val = 1 := by
    change v.val + v.val i • (v.val + 1) = 1
    rw [vi,one_smul,← add_assoc,twice,zero_add]
  have inj := (show LeftInverse T T from inv).injective
  apply regular_dual_iff.mp
  have ker : LinearMap.ker (T.comp A.mulVecLin) = LinearMap.ker A.mulVecLin := by
    ext x
    rw [LinearMap.mem_ker,LinearMap.mem_ker,LinearMap.comp_apply,← map_zero T,inj.eq_iff,map_zero]
  rw [Kp.dual_eq_kernel shows,← ker]
  apply Pair.graphicKernel
  intro e
  rw [LinearMap.comp_apply,mulVecLin_apply,mulVec_single_one,Nat.card_coe_set_eq]
  by_contra! high
  exact omitV e (inj ((full_support le_rfl high).trans toOne.symm))

theorem rank_three (low : finrank (ZMod 2) U ≤ 3) (bad : ¬ Regular U) :
    ∃ f : Point → E, Injective f ∧ copies U f = fano := by
  have rank : finrank (ZMod 2) U = 3 := by
    by_contra fail
    obtain ⟨A,h⟩ := present (U := U) rfl
    exact bad (light h (by omega))
  obtain ⟨A,h⟩ := present rank
  have all (v : Point) : ∃ e, A.col e = v.val := by
    by_contra! omitV
    exact bad (missing h v omitV)
  choose f col using all
  refine ⟨f,fun x y e ↦ Subtype.ext ((col x).symm.trans
    ((congrArg A.col e).trans (col y))),?_⟩
  ext z
  constructor
  · rintro ⟨w,hw,rfl⟩
    obtain ⟨u,hu⟩ := (h w).mp hw
    refine ⟨u,funext fun i ↦ ?_⟩
    change u ⬝ᵥ i.val = w (f i)
    rw [hu,col]
  rintro ⟨u,rfl⟩
  refine ⟨fun e ↦ u ⬝ᵥ A.col e,(h _).mpr ⟨u,fun _ ↦ rfl⟩,funext fun i ↦ ?_⟩
  change u ⬝ᵥ A.col (f i) = u ⬝ᵥ i.val
  rw [col]

end Seven

theorem fanoObstruction : FanoObstruction := by
  refine ⟨card_point,fano_bad,?_⟩
  intro E _ U bad
  obtain ⟨I,_,V,small,h,fail⟩ := Tutte.tiny_obstruction bad
  by_cases low : finrank (ZMod 2) V ≤ 3
  · obtain ⟨f,inj,eq⟩ := Seven.rank_three low fail
    exact .inl (eq ▸ h.read_inj inj)
  have low' : finrank (ZMod 2) (dual V) ≤ 3 := by
    rw [finrank_dual]
    exact Nat.sub_le_iff_le_add.mpr
      (small.trans (Nat.add_le_add_left (show 4 ≤ finrank (ZMod 2) V by omega) 3))
  obtain ⟨f,inj,eq⟩ := Seven.rank_three low' (fun hv ↦ fail (regular_dual_iff.mp hv))
  have minor : HasMinor (dual V) fano := eq ▸ Minor.refl.has.read_inj inj
  exact .inr (h.trans (by simpa only [dual_dual] using minor.dual))

theorem smallRegular {E : Type} [Fintype E] (U : Space E)
    (small : Fintype.card E ≤ 6) : Regular U := by
  by_contra bad
  have no (V : Space Point) (h : HasMinor U V) : False := by
    obtain ⟨_,f,inj,_⟩ := (Grid.readMinor _ _).mp h
    have := Fintype.card_le_of_injective f inj
    rw [card_point] at this
    omega
  exact (fanoObstruction.2.2 U bad).elim (no _) (no _)

theorem estimates : Estimates := by
  refine ⟨cutRestriction,Paper.S2.metricLaws,Flag.split,?_⟩
  intro E _ U V X
  refine ⟨cutOrder_le_add_two_mul_distance U V X,cutSum_sectionSpace_le U X,
    le_cutSum_project U X,codimSum_cutSum_section U X,codimSum_cutSum_project U X,
    smallRegular U,?_⟩
  intro F _ W
  refine ⟨regularDistance_directSum_le U W, le_antisymm ?_ ?_,fun _ surj ↦ regularDistance_copies surj U⟩
  · simpa only [regular_bot.zero,add_zero] using
      regularDistance_directSum_le U (⊥ : Space F)
  have h := regularDistance_copies_le Sum.inl (directSum U (⊥ : Space F))
  rwa [copies_inl] at h

end GroupOptimization.GeneralDeltaIP.Astra.Regular
