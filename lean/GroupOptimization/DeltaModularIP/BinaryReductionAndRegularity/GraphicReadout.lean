import GroupOptimization.DeltaModularIP.BinaryReductionAndRegularity.GraphicReadoutHelpers
import GroupOptimization.DeltaModularIP.BinaryReductionAndRegularity.ReadoutCalculusHelpers
import GroupOptimization.DeltaModularIP.GraphicReadouts

noncomputable section

namespace GroupOptimization.DeltaModularIP

open Module Matrix Function GroupSFM.Machine
open scoped Classical
open GroupOptimization.DeltaModularIP renaming pin → pinned
open BinaryReduction

variable {E : Type} [Fintype E]

open Shared

section GraphicLemmas

open PairRepair

variable {O : Type} [Fintype O]

/-- Appendix B.4. A chart tests bijectivity by vanishing and extension on ambient words. -/
private theorem graphicReadout_aux_chart {I : Type} (U : BinarySpace I) (B : Set I) :
    GraphicReadouts.CoordinateBasis U B ↔ chart U B := by
  change GraphicReadouts.CoordinateBasis U B ↔ IsCoordinateBasis.Pointwise U B
  simp only [GraphicReadouts.CoordinateBasis, IsCoordinateBasis.pointwise_iff]

omit [Fintype E] [Fintype O] in
private theorem graphicReadout_aux_bases (U : ReadoutRelation E O) (A : Set O) :
    Bijective (fun x : U ↦ fun i : A ↦ x.val (.inr i.val)) ↔
      GraphicReadouts.CoordinateBasis U (Sum.inr '' A) := by
  rw [graphicReadout_aux_chart]
  constructor
  · rintro ⟨inj, onto⟩
    constructor
    · intro x hx hz
      exact congrArg Subtype.val (inj (a₁ := ⟨x, hx⟩) (a₂ := 0)
        (funext fun i ↦ hz _ ⟨_, i.property, rfl⟩))
    · intro y
      obtain ⟨x, eq⟩ := onto (fun i ↦ y (.inr i.val))
      refine ⟨x.val, x.property, ?_⟩
      rintro _ ⟨i, hi, rfl⟩
      exact congrFun eq ⟨i, hi⟩
  · rintro ⟨sees, onto⟩
    constructor
    · intro x y eq
      apply Subtype.ext
      refine sees.agree x.property y.property ?_
      rintro _ ⟨i, hi, rfl⟩
      exact congrFun eq ⟨i, hi⟩
    · intro y
      obtain ⟨x, hx, eq⟩ := onto (Sum.elim (0 : E → ZMod 2)
        (fun i ↦ if hi : i ∈ A then y ⟨i, hi⟩ else 0))
      refine ⟨⟨x, hx⟩, funext fun i ↦ ?_⟩
      simpa only [Sum.elim_inr, dite_eq_left i.property] using eq _ ⟨_, i.property, rfl⟩

omit [Fintype E] [Fintype O] in
private theorem graphicReadout_aux_witness (S : ReadoutRelation E O) :
    witnessDimension S = GraphicReadouts.t S := by
  unfold witnessDimension GraphicReadouts.t
  apply congrArg sSup
  ext r
  constructor
  · rintro ⟨Y, B, dis, basis, rfl⟩
    refine ⟨_, ⟨⟨Y, rfl⟩, fun i ↦ Sum.inr '' B i, ?_,
      fun i ↦ ⟨Set.image_subset_range _ _, (graphicReadout_aux_bases _ _).mp (basis i)⟩⟩, rfl⟩
    intro i j ne
    exact Set.disjoint_image_of_injective Sum.inr_injective (dis ne)
  · rintro ⟨_, ⟨⟨Y, rfl⟩, B, dis, basis⟩, rfl⟩
    refine ⟨Y, fun i ↦ Sum.inr ⁻¹' B i, fun i j ne ↦ (dis ne).preimage _, ?_, rfl⟩
    intro i
    rw [graphicReadout_aux_bases, Set.image_preimage_eq_of_subset (basis i).1]
    exact (basis i).2

private theorem graphicReadout_aux_limit (S : ReadoutRelation E O) :
    Limit S (output E O) (witnessDimension S) := by
  rw [graphicReadout_aux_witness]
  intro U sec three
  obtain ⟨B, ⟨dis, inside⟩, charts, _⟩ := threeCharts_of_basis chartOn U _ three
  apply le_csSup _ (show finrank (ZMod 2) U ∈
    {n | ∃ X, GraphicReadouts.Witness S X ∧ finrank (ZMod 2) X = n} from
      ⟨U, ⟨sec, B, dis, fun i ↦
        ⟨(inside i).1, (graphicReadout_aux_chart _ _).mpr (charts i)⟩⟩, rfl⟩)
  refine ⟨finrank (ZMod 2) S, ?_⟩
  rintro _ ⟨X, hx, rfl⟩
  exact Submodule.finrank_mono (section_le hx.1)

omit [Fintype E] [Fintype O] in
private theorem graphicReadout_aux_physical (D : Display E O) (B : Set (E ⊕ O))
    (sub : B ⊆ physical E O) (basis : GraphicReadouts.CoordinateBasis D.readout B) :
    IsCoordinateBasis D.T (Sum.inl ⁻¹' B) := by
  have basis := (graphicReadout_aux_chart _ _).mp basis
  have mem (x : D.T) : Sum.elim x.val (D.P x) ∈ D.readout :=
    (readoutCalculus_aux_graph D _).mpr ⟨x, rfl, rfl⟩
  constructor
  · intro x y eq
    have same := basis.1.agree (mem x) (mem y) (by
      intro i hi
      obtain ⟨e, rfl⟩ := sub hi
      exact congrFun eq ⟨e, hi⟩)
    exact Subtype.ext (congrArg (Relations.phys E O) same)
  · intro y
    let A := (Sum.inl : E → E ⊕ O) ⁻¹' B
    let v := fun i ↦ if hi : i ∈ A then y ⟨i, hi⟩ else 0
    obtain ⟨w, hw, eq⟩ := basis.2 (Sum.elim v 0)
    obtain ⟨x, hx, _⟩ := (readoutCalculus_aux_graph D _).mp hw
    refine ⟨x, funext fun i ↦ ?_⟩
    exact (congrFun hx.symm i.val).trans ((eq (.inl i.val) i.property).trans
      (dite_eq_left i.property))

omit [Fintype O] in
private theorem graphicReadout_aux_array (D : Display E O) (k : ℕ) (h : arrayRank D ≤ k) :
    GraphicReadouts.ArrayBound D.T D.P k := by
  intro B sub basis
  let A := (Sum.inl : E → E ⊕ O) ⁻¹' B
  have bij := graphicReadout_aux_physical D B sub basis
  have upper : arrayCost D A ≤ k := by
    refine le_trans (le_csSup ?_ (show arrayCost D A ∈
      {r | ∃ B : Set E, IsCoordinateBasis D.T B ∧ arrayCost D B = r} from ⟨A, bij, rfl⟩)) h
    refine (Set.finite_range (arrayCost D)).bddAbove.mono ?_
    rintro _ ⟨C, _, rfl⟩
    exact ⟨C, rfl⟩
  let costs : Set ℕ := {r | ∃ (x : A → D.T) (Q : A → O → ZMod 2),
    (∀ b c : A, (x b).val c.val = if c = b then 1 else 0) ∧
    (∀ b, (support (Q b)).ncard ≤ 2) ∧
    finrank (ZMod 2) (Submodule.span (ZMod 2) (Set.range fun b ↦ D.P (x b) - Q b)) = r}
  have nonempty : costs.Nonempty := by
    choose x hx using fun b : A ↦ bij.2 (fun c ↦ if c = b then 1 else 0)
    exact ⟨_, x, 0, fun b c ↦ congrFun (hx b) c, fun _ ↦ by simp, rfl⟩
  obtain ⟨x, Q, hx, small, eq⟩ := Nat.sInf_mem nonempty
  refine ⟨_, eq.trans_le upper, ?_⟩
  intro i hi w hw
  obtain ⟨b, rfl⟩ := sub hi
  let a : A := ⟨b, hi⟩
  obtain ⟨u, hu, ho⟩ := (readoutCalculus_aux_graph D w).mp hw.1
  have same : u = x a := by
    apply bij.1
    funext c
    change u.val c.val = (x a).val c.val
    rw [hx, ← hu]
    change w (.inl c.val) = _
    rw [hw.2 _ c.property]
    simp [a, Subtype.ext_iff]
  refine ⟨D.P (x a) - Q a, Submodule.subset_span (Set.mem_range_self a), ?_⟩
  change Relations.wt (Relations.marks E O w - _) ≤ 2
  rw [ho, same, sub_sub_cancel]
  exact small a

end GraphicLemmas

section RepairBound

open GraphicReadouts (t weight outputs longThreshold cleanThreshold h₀ h₁)
open private longVectors_aux_active from GroupOptimization.DeltaModularIP.GraphicReadouts

variable {O : Type} [Fintype O]

private theorem graphicReadout_aux_step {a b c : ℕ} (h : a + c ≤ b) :
    h₀ a + c ≤ h₀ b := by
  unfold h₀
  by_cases ha : a = 0
  · simp only [ha, ↓reduceIte]
    split <;> omega
  have hb : b ≠ 0 := by omega
  simp only [ite_eq_right ha,ite_eq_right hb]
  have ab : a ≤ b := by omega
  have small : cleanThreshold a ≤ cleanThreshold b := by
    unfold cleanThreshold GraphicReadouts.blockCount
    gcongr
  have few : longThreshold a ≤ longThreshold b := by
    unfold longThreshold
    gcongr
    omega
  have := Nat.mul_le_mul (Nat.mul_le_mul_left 3 small) few
  omega

private theorem graphicReadout_aux_mono : Monotone h₀ := by
  intro a b h
  exact graphicReadout_aux_step (c := 0) h

/-- The active outputs are covered by a basis of projected short words.
Each live position occurs in an elementary summand of a section vector. -/
private theorem graphicReadout_aux_active (S X : ReadoutRelation E O) (sec : GraphicReadouts.IsSection S X)
    (m : ℕ) (short : ∀ x, Elementary S x → weight (outputs E O x) ≤ m) :
    (GraphicReadouts.active X).ncard ≤ m * finrank (ZMod 2) X := by
  change (Relations.active X).ncard ≤ _
  rw [PairRepair.activeIdentity X]
  apply longVectors_aux_active X _ _ _ (Submodule.finrank_map_le _ _)
  rintro i ⟨⟨z,hz,nz⟩,_⟩
  obtain ⟨A,el,_,sum⟩ := (elementaryDecomposition.1 X).2 z hz
  have hit : ∃ x ∈ A, x i ≠ 0 := by
    by_contra! none
    apply nz
    rw [← sum, Finset.sum_apply]
    exact Finset.sum_eq_zero none
  obtain ⟨x,hx,ne⟩ := hit
  refine ⟨x,(el x hx).1,ne,?_⟩
  rw [PairRepair.size_output]
  obtain ⟨Y,rfl⟩ := sec
  exact short x ((elementaryDecomposition.1 S).1 Y x (el x hx))

/-- Each reduction spends at most the drop in witness dimension. At the
terminal step enlarge a maximum clean section's ambient relation and keep
the even part, which still contains the starting relation of that step. -/
private theorem graphicReadout_aux_evenRepair (S : ReadoutRelation E O) (he : GraphicReadouts.EvenRelation S) :
    ∃ R, GraphicReadouts.EvenRelation R ∧ GraphicReadouts.PairGenerating R ∧
      dist S R ≤ h₀ (t S) := by
  generalize h : t S = n
  induction n using Nat.strong_induction_on generalizing S with
  | ind n ih =>
    by_cases zero : n = 0
    · have lim := graphicReadout_aux_limit S
      rw [graphicReadout_aux_witness,h,zero] at lim
      exact ⟨S,he,(PairRepair.zeroLimit S).mp lim,(Binary.distance_self S).trans_le (Nat.zero_le _)⟩
    have pos : 1 ≤ n := by omega
    have reduce (V : ReadoutRelation E O) (ev : GraphicReadouts.EvenRelation V)
        (cost : ℕ) (lo : t V + cost ≤ n) (lt : t V < n) (hc : dist S V ≤ cost) :
        ∃ R, GraphicReadouts.EvenRelation R ∧ GraphicReadouts.PairGenerating R ∧
          dist S R ≤ h₀ n := by
      obtain ⟨R,e,p,b⟩ := ih _ lt V ev rfl
      exact ⟨R,e,p,(Binary.distance_triangle S V R).trans
        ((Nat.add_le_add hc b).trans ((add_comm _ _).trans_le (graphicReadout_aux_step lo)))⟩
    by_cases lng : ∃ x, Elementary S x ∧ longThreshold n < weight (outputs E O x)
    · obtain ⟨a,ha,V,sub,dim,low⟩ := longVectors S n he h pos lng
      refine reduce V (fun x hx ↦ he x (sub hx)) a low (by omega) ?_
      change Binary.distance S V ≤ a
      rw [Binary.distance_comm, Binary.distance_of_le sub]
      omega
    push Not at lng
    by_cases big : ∃ X, GraphicReadouts.IsSection S X ∧ GraphicReadouts.Clean X ∧
        cleanThreshold n < finrank (ZMod 2) X
    · obtain ⟨V,sub,ev,dim,low⟩ := largeCleanSections S n he h pos big
      refine reduce V ev 1 (by omega) (by omega) ?_
      change Binary.distance S V ≤ 1
      rw [Binary.distance_of_le sub]
      omega
    push Not at big
    obtain ⟨s,r,best⟩ := PairRepair.maxClean S
    obtain ⟨X,sec,clean,_,count⟩ := best.1
    have few : r ≤ cleanThreshold n * longThreshold n := by
      rw [← count, mul_comm]
      exact (graphicReadout_aux_active S X sec _ lng).trans (Nat.mul_le_mul_left _ (big X sec clean))
    obtain ⟨W,sub,dim,gen⟩ := enlargement S s r he best
    obtain ⟨R,lo,hi,ev,pairs⟩ := PairRepair.evenExtension S W sub he gen
    refine ⟨R,ev,pairs,?_⟩
    change Binary.distance S R ≤ _
    rw [Binary.distance_of_le lo, h₀, ite_eq_right zero, mul_assoc, Nat.sub_le_iff_le_add, add_comm _ (finrank (ZMod 2) S)]
    exact (Submodule.finrank_mono hi).trans (dim.trans
      (Nat.add_le_add_left ((Nat.mul_le_mul_left 3 few).trans (Nat.le_add_left _ n)) _))

end RepairBound

section ReadoutParity

open GraphicReadouts (outputs weight t h₀)

variable {O : Type} [Fintype O]

private def graphicReadout_aux_del (E O : Type) :
    (E ⊕ (O ⊕ Unit) → ZMod 2) →ₗ[ZMod 2] (E ⊕ O → ZMod 2) :=
  read (ZMod 2) (Sum.map id Sum.inl)

omit [Fintype E] in
private theorem graphicReadout_aux_round (x : E ⊕ O → ZMod 2) :
    graphicReadout_aux_del E O (graphicReadout_aux_add E O x) = x := by
  funext i
  cases i <;> rfl

omit [Fintype E] in
private theorem graphicReadout_aux_liftEven (S : ReadoutRelation E O) :
    GraphicReadouts.EvenRelation (S.map (graphicReadout_aux_add E O)) := by
  rintro _ ⟨x,_,rfl⟩
  rw [Fintype.sum_sum_type]
  conv_lhs => rhs; rw [Fintype.sum_unique]
  exact CharTwo.add_self_eq_zero (∑ i, x (.inr i))

private theorem graphicReadout_aux_light (x : O → ZMod 2) (hx : weight x ≤ 2) :
    weight (graphicReadout_aux_parity O x) ≤ 2 := by
  by_cases zero : ∑ i, x i = 0
  · have sub : support (graphicReadout_aux_parity O x) ⊆ Sum.inl '' support x := by
      rintro (i|⟨⟩) hi
      · exact ⟨i,hi,rfl⟩
      · exact (hi zero).elim
    exact (Set.ncard_le_ncard sub).trans ((Set.ncard_image_le (support x).toFinite).trans hx)
  have small : (support x).ncard ≤ 1 := by
    rw [Pair.sum_eq_support_card, Nat.card_coe_set_eq] at zero
    unfold weight at hx
    by_contra! large
    rw [show (support x).ncard = 2 by omega] at zero
    exact zero (by decide)
  have sub : support (graphicReadout_aux_parity O x) ⊆ insert (.inr ()) (Sum.inl '' support x) := by
    rintro (i|⟨⟩) hi
    · exact .inr ⟨i,hi,rfl⟩
    · exact .inl rfl
  exact (Set.ncard_le_ncard sub).trans ((Set.ncard_insert_le _ _).trans
    (Nat.add_le_add_right ((Set.ncard_image_le (support x).toFinite).trans small) 1))

omit [Fintype E] in
private theorem graphicReadout_aux_onPins (S : ReadoutRelation E O) (Y : Set E) :
    GraphicReadouts.attainable (S.map (graphicReadout_aux_add E O)) Y =
      (GraphicReadouts.attainable S Y).map (graphicReadout_aux_parity O) := by
  ext y
  constructor
  · rintro ⟨_,⟨⟨x,hx,rfl⟩,hz⟩,rfl⟩
    refine ⟨_,⟨x,⟨hx,LinearMap.mem_ker.mpr ?_⟩,rfl⟩,rfl⟩
    funext i
    obtain ⟨i,e,he,rfl⟩ := i
    exact congrFun (LinearMap.mem_ker.mp hz) ⟨_,⟨e,he,rfl⟩⟩
  · rintro ⟨_,⟨x,⟨hx,hz⟩,rfl⟩,rfl⟩
    refine ⟨_,⟨⟨x,hx,rfl⟩,LinearMap.mem_ker.mpr ?_⟩,rfl⟩
    funext i
    obtain ⟨i,e,he,rfl⟩ := i
    exact congrFun (LinearMap.mem_ker.mp hz) ⟨_,⟨e,he,rfl⟩⟩

/-- Append an output reading the total parity before the repair. Removing
it after the repair contracts distance and preserves pair generation. -/
private theorem graphicReadout_aux_general (S : ReadoutRelation E O) (k : ℕ)
    (pins : GraphicReadouts.PinnedDistances S k) :
    ∃ R, GraphicReadouts.PairGenerating R ∧ dist S R ≤ h₀ (3*k) := by
  let V := S.map (graphicReadout_aux_add E O)
  have near : GraphicReadouts.PinnedDistances V k := by
    intro Y
    obtain ⟨U,pairs,low⟩ := pins Y
    refine ⟨U.map (graphicReadout_aux_parity O),?_,?_⟩
    · apply Submodule.map_le_iff_le_comap.mpr
      refine pairs.trans (Submodule.span_le.mpr ?_)
      rintro x ⟨hx,small⟩
      exact Submodule.subset_span ⟨⟨x,hx,rfl⟩,graphicReadout_aux_light x small⟩
    · unfold V
      rw [graphicReadout_aux_onPins]
      exact (Binary.distance_map_le _ _ _).trans low
  obtain ⟨W,_,gen,cost⟩ := graphicReadout_aux_evenRepair V (graphicReadout_aux_liftEven S)
  have back : V.map (graphicReadout_aux_del E O) = S := by
    unfold V
    rw [← Submodule.map_comp,
      show (graphicReadout_aux_del E O).comp (graphicReadout_aux_add E O) = LinearMap.id from
        LinearMap.ext (fun x ↦ graphicReadout_aux_round x), Submodule.map_id]
  refine ⟨W.map (graphicReadout_aux_del E O), ?_, ?_⟩
  · exact readoutCalculus_aux_map W _ (read (ZMod 2) Sum.inl) (fun _ _ ↦ rfl)
      (fun _ ↦ rfl) (fun x ↦ Set.ncard_le_ncard_of_injOn Sum.inl (fun _ hi ↦ hi)
        Sum.inl_injective.injOn) gen
  · have bound := (Binary.distance_map_le V W (graphicReadout_aux_del E O)).trans
      (cost.trans (graphicReadout_aux_mono (witnessBound V k near)))
    rw [back] at bound
    exact bound

end ReadoutParity

/-- Theorem 6.8 (Graphic readout). Witness dimension t is at most three times the array rank.
Every even relation has an even pair-generating repair within `h₀ t`. If each physical pinning gives
outputs within k of a space spanned in weight ≤ 2, a pair-generating repair costs ≤ `h₀ (3 * k)`.
One display repair within `h₁ k` works for all linear extensions and preserves evenness. -/
theorem graphicReadout :
    ∀ {E O : Type} [Fintype E] [Fintype O],
      (∀ D : Display E O, GraphicReadouts.t D.readout ≤ 3 * arrayRank D) ∧
      (∀ S : ReadoutRelation E O, GraphicReadouts.EvenRelation S →
        ∃ S' : ReadoutRelation E O, GraphicReadouts.EvenRelation S' ∧ GraphicReadouts.PairGenerating S' ∧
          dist S S' ≤ GraphicReadouts.h₀ (GraphicReadouts.t S)) ∧
      (∀ (S : ReadoutRelation E O) (k : ℕ),
        GraphicReadouts.PinnedDistances S k →
        ∃ S' : ReadoutRelation E O, GraphicReadouts.PairGenerating S' ∧ dist S S' ≤ GraphicReadouts.h₀ (3 * k)) ∧
      (∀ (D : Display E O) (k : ℕ), arrayRank D ≤ k →
        ∃ D' : Display E O, D'.PairBound ∧ dist D.readout D'.readout ≤ GraphicReadouts.h₁ k ∧
          dist D.T D'.T ≤ GraphicReadouts.h₁ k ∧ dist D.physicalKernel D'.physicalKernel ≤ GraphicReadouts.h₁ k ∧
          (∀ P, ExtendsDisplay D P → ∃ P', ExtendsDisplay D' P' ∧
            finrank (ZMod 2) (LinearMap.range (P - P')) ≤ GraphicReadouts.h₁ k) ∧
          (GraphicReadouts.EvenRelation D.readout → GraphicReadouts.EvenRelation D'.readout)) := by
  intro E O _ _
  have pinned (D : Display E O) (k : ℕ) (h : arrayRank D ≤ k) :
      GraphicReadouts.PinnedDistances D.readout k :=
    arraysGivePinnedDistances D.T D.P k (graphicReadout_aux_array D k h)
  refine ⟨fun D ↦ witnessBound D.readout _ (pinned D _ le_rfl),
    graphicReadout_aux_evenRepair, graphicReadout_aux_general, ?_⟩
  intro D k hk
  let b := GraphicReadouts.h₀ (3 * k)
  have repair : ∃ R, GraphicReadouts.PairGenerating R ∧ dist D.readout R ≤ b ∧
      (GraphicReadouts.EvenRelation D.readout → GraphicReadouts.EvenRelation R) := by
    by_cases ev : GraphicReadouts.EvenRelation D.readout
    · obtain ⟨R,he,gen,cost⟩ := graphicReadout_aux_evenRepair D.readout ev
      exact ⟨R,gen,cost.trans (graphicReadout_aux_mono
        (witnessBound D.readout k (pinned D k hk))),fun _ ↦ he⟩
    obtain ⟨R,gen,cost⟩ := graphicReadout_aux_general D.readout k (pinned D k hk)
    exact ⟨R,gen,cost,fun he ↦ (ev he).elim⟩
  obtain ⟨R,gen,cost,ev⟩ := repair
  obtain ⟨D',pairs,dom,ker,graphs,ext,sub⟩ := readoutCalculus_aux_extract D R b gen cost
  have twice : b ≤ GraphicReadouts.h₁ k := by change b ≤ 2*b; omega
  refine ⟨D',pairs,graphs,dom.trans twice,ker.trans twice,?_,
    fun he x hx ↦ ev he x (sub hx)⟩
  intro P hp
  obtain ⟨P',he,rank⟩ := ext P hp
  exact ⟨P',he,rank.trans twice⟩

end GroupOptimization.DeltaModularIP
end
