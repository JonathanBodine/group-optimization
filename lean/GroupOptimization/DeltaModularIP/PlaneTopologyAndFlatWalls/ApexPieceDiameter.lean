import GroupOptimization.DeltaModularIP.PlaneTopologyAndFlatWalls.ApexPieceDiameterHelpers
import GroupOptimization.DeltaModularIP.PlaneTopologyAndFlatWalls.ConnectivityOfMinors
import GroupOptimization.DeltaModularIP.PlaneTopologyAndFlatWalls.ConnectivityOfRegion
import GroupOptimization.DeltaModularIP.PlaneTopologyAndFlatWalls.IndependenceAcrossAnnulus
import GroupOptimization.DeltaModularIP.PlaneTopologyAndFlatWalls.ProjectionRanks

noncomputable section

namespace GroupOptimization.DeltaModularIP

open Module
open scoped Classical
open Function
open PlaneWall

section

variable {p b α p' : ℕ} {A : Central p b α}

private theorem apexPieceDiameter_aux_add {E : Type} [Fintype E] (V : BinarySpace E) (Y : Set E)
    {S T : Set E} (hd : Disjoint S T) (hs : Splits (proj V (S ∪ T)) (Subtype.val ⁻¹' S)) :
    conn (proj V (S ∪ T)) (Subtype.val ⁻¹' Y) =
    conn (proj V S) (Subtype.val ⁻¹' Y) + conn (proj V T) (Subtype.val ⁻¹' Y) := by
  have rk := (projectionRanks V Y).2.2.1
  have add (B : Set E) :
      rankOn V ((S ∪ T) ∩ B) = rankOn V (S ∩ B) + rankOn V (T ∩ B) := by
    rw [Set.union_inter_distrib_right]
    exact ((rk _ _ (hd.mono Set.inter_subset_left Set.inter_subset_left)).mp
      (apexPieceDiameter_aux_project V Set.inter_subset_left Set.subset_union_left
        (Set.inter_subset_left.trans Set.subset_union_right)
        (hd.symm.mono_left Set.inter_subset_left) hs)).symm
  have big := projectionRanks_aux_cut V (S ∪ T) Y
  rw [add,add,← (rk _ _ hd).mp hs] at big
  have l := projectionRanks_aux_cut V S Y
  have r := projectionRanks_aux_cut V T Y
  omega

private theorem apexPieceDiameter_aux_many {E : Type} [Fintype E] (V : BinarySpace E) (Y : Set E)
    (D : ℕ → Set E) (K : Finset ℕ)
    (hit : ∀ k ∈ K, ¬ Splits (proj V (D k)) (Subtype.val ⁻¹' Y))
    (sep : ∀ k ∈ K, ∀ S : Set E, S ⊆ ⋃ i < k, D i →
      Disjoint S (D k) ∧ Splits (proj V (S ∪ D k)) (Subtype.val ⁻¹' S)) :
    K.card ≤ conn V Y := by
  have bound : K.card ≤ conn (proj V (⋃ i ∈ K, D i)) (Subtype.val ⁻¹' Y) := by
    induction K using Finset.induction_on_max with
    | empty => simp
    | insert k s lt ih =>
      have h : k ∉ s := fun a ↦ (lt k a).false
      specialize ih (fun i hi ↦ hit i (Finset.mem_insert_of_mem hi))
        (fun i hi ↦ sep i (Finset.mem_insert_of_mem hi))
      obtain ⟨dis,sp⟩ := sep k (Finset.mem_insert_self ..) (⋃ i ∈ s, D i)
        (Set.iUnion₂_mono' fun i hi ↦ ⟨i,lt i hi,Set.Subset.rfl⟩)
      have pos : 0 < conn (proj V (D k)) (Subtype.val ⁻¹' Y) :=
        Nat.pos_of_ne_zero (hit k (Finset.mem_insert_self ..))
      rw [Finset.card_insert_of_notMem h,Finset.set_biUnion_insert,Set.union_comm,
        apexPieceDiameter_aux_add V Y dis sp]
      omega
  refine bound.trans ((connectivityOfMinors V Y).1 _ _ ?_)
  refine ⟨Set.univ,Set.subset_univ _,?_⟩
  have eq : sect V Set.univ = proj V Set.univ := by
    rw [sect,Set.compl_univ]
    have hz : LinearMap.ker (read (ZMod 2) (Subtype.val : (∅ : Set E) → E)) = ⊤ :=
      top_unique fun _ _ ↦ LinearMap.mem_ker.mpr (funext fun i ↦ (Set.notMem_empty _ i.property).elim)
    rw [hz,inf_top_eq]
  rw [eq,proj,proj,← Submodule.map_comp]
  rfl

private def apexPieceDiameter_aux_ring (c : ℝ × ℝ) (α k : ℕ) : Region :=
  ⟨c,some (18*k*scale α),18*k*scale α + 9*scale α⟩

private def apexPieceDiameter_aux_gap (c : ℝ × ℝ) (α k : ℕ) : Region :=
  ⟨c,some (18*k*scale α - 9*scale α + α),18*k*scale α - α⟩

private theorem apexPieceDiameter_aux_fit (p b α : ℕ) :
    ∀ᶠ h in Filter.atTop, ∀ (A : Central p b α), A.Hc.h = h →
      ∀ u ∈ box h (1/4), ∀ k ∈ Finset.Icc 1 (6 * 130^2 + 3),
        let U := apexPieceDiameter_aux_ring (coord u) α k
        Admissible A U ∧ Admissible A U.middle ∧
        Admissible A (apexPieceDiameter_aux_gap (coord u) α k) := by
  obtain ⟨N,hN⟩ := exists_nat_gt (24 * theta α + 1)
  filter_upwards [Filter.eventually_ge_atTop N] with h hh
  intro A he u hu k hk
  subst h
  have hlarge : 24 * theta α + 1 < (A.Hc.h : ℝ) := hN.trans_le (by exact_mod_cast hh)
  have fit (x : ℝ × ℝ) (hx : ‖x - coord u‖ ≤ theta α) :
      |x.1 - (center A.Hc.h).1| ≤ (1/3)*(2*A.Hc.h-1 : ℝ)/2 ∧
      |x.2 - (center A.Hc.h).2| ≤ (1/3)*(A.Hc.h-1 : ℝ)/2 := by
    simp only [Prod.norm_def,max_le_iff,Prod.fst_sub,Prod.snd_sub,Real.norm_eq_abs] at hx
    have hx₁ := abs_le.mp hx.1
    have hx₂ := abs_le.mp hx.2
    have hu₁ := abs_le.mp hu.2.1
    have hu₂ := abs_le.mp hu.2.2
    constructor <;> apply abs_le.mpr <;> constructor <;>
      linarith only [hx₁,hx₂,hu₁,hu₂,hlarge,Nat.cast_nonneg (α := ℝ) A.Hc.h]
  have ha : (0 : ℝ) ≤ α := Nat.cast_nonneg _
  have hs : 0 ≤ scale α := by unfold scale; positivity
  have low : (1 : ℝ) ≤ k := by exact_mod_cast (Finset.mem_Icc.mp hk).1
  have high : (k : ℝ) ≤ 6*130^2+3 := by exact_mod_cast (Finset.mem_Icc.mp hk).2
  have lo := mul_le_mul_of_nonneg_right low hs
  have hi := mul_le_mul_of_nonneg_right high hs
  dsimp only [Admissible,apexPieceDiameter_aux_ring,apexPieceDiameter_aux_gap,Region.middle]
  unfold theta scale at *
  refine ⟨⟨⟨?_,?_⟩,fun x hx ↦ fit x (hx.trans ?_)⟩,⟨⟨?_,?_⟩,fun x hx ↦ fit x (hx.trans ?_)⟩,
    ⟨⟨?_,?_⟩,fun x hx ↦ fit x (hx.trans ?_)⟩⟩ <;> linarith only [lo,hi,ha]

private theorem apexPieceDiameter_aux_radius (A : Central p b α) {c : ℝ × ℝ} {k : ℕ} {e : A.R}
    (he : e ∈ touching A (apexPieceDiameter_aux_ring c α k)) :
    ∀ u ∈ A.loc e, 18*k*scale α - α < ‖coord u - c‖ ∧
      ‖coord u - c‖ ≤ 18*k*scale α + 9*scale α + α := by
  obtain ⟨v,hv,⟨hs,hi⟩,hn⟩ := he
  change ‖coord v - c‖ ≤ 18*k*scale α + 9*scale α at hi
  have lo : 18*k*scale α < ‖coord v - c‖ := lt_of_not_ge fun h ↦ hn ⟨hs,h⟩
  intro u hu
  have left := dist_triangle (coord u) (coord v) c
  have right := dist_triangle (coord v) (coord u) c
  simp only [dist_eq_norm] at left right
  constructor
  · linarith only [right,lo,independenceAcrossAnnulus_aux_size A e v hv u hu]
  linarith only [left,hi,independenceAcrossAnnulus_aux_size A e u hu v hv]

private theorem apexPieceDiameter_aux_before (A : Central p b α) {c : ℝ × ℝ} {i k : ℕ}
    (lt : i < k) : touching A (apexPieceDiameter_aux_ring c α i) ⊆
      inside A (apexPieceDiameter_aux_gap c α k) := by
  intro e he
  refine ⟨_,rfl,fun u hu ↦ ⟨(independenceAcrossAnnulus_aux_sites A e).2 hu,?_⟩⟩
  have step : (i : ℝ) + 1 ≤ k := by exact_mod_cast lt
  have le := mul_le_mul_of_nonneg_right step (by unfold scale; positivity : 0 ≤ scale α)
  change ‖coord u - c‖ ≤ 18*k*scale α - 9*scale α + α
  linarith only [le,(apexPieceDiameter_aux_radius A he u hu).2]

private theorem apexPieceDiameter_aux_after (A : Central p b α) (c : ℝ × ℝ) (k : ℕ) :
    touching A (apexPieceDiameter_aux_ring c α k) ⊆ outside A (apexPieceDiameter_aux_gap c α k) ∧
    Disjoint (touching A (apexPieceDiameter_aux_ring c α k))
      (inside A (apexPieceDiameter_aux_gap c α k)) := by
  have out : touching A (apexPieceDiameter_aux_ring c α k) ⊆
      outside A (apexPieceDiameter_aux_gap c α k) :=
    fun _ he ↦ Set.disjoint_left.mpr fun u hu hb ↦
      (apexPieceDiameter_aux_radius A he u hu).1.not_ge hb.2
  refine ⟨out,Set.disjoint_left.mpr ?_⟩
  rintro e he ⟨r,hr,h⟩
  obtain ⟨v,hv⟩ := (independenceAcrossAnnulus_aux_sites A e).1
  have eq : 18*k*scale α - 9*scale α + α = r := Option.some.inj hr
  have le : r ≤ 18*k*scale α - α := by unfold scale at eq ⊢; linarith [Nat.cast_nonneg (α := ℝ) α]
  exact Set.disjoint_left.mp (out he) hv ⟨(h hv).1,(h hv).2.trans le⟩

private theorem apexPieceDiameter_aux_hit (P : Pieces A) (B : Set A.R)
    (U : Region) (adm : Admissible A U) (mid : U.middle.points A.Hc.h ⊆ U.points A.Hc.h)
    (meet : (B ∩ touching A U.middle).Nonempty)
    (sp : Splits (proj P.U (touching A U)) (Subtype.val ⁻¹' B)) :
    ∃ l ∈ links A.Hc.h, (A.Hc.path l ∩ (Subtype.val '' B)).Nonempty ∧
      ∃ e : A.R, e.val ∈ A.Hc.path l ∧ e ∈ touching A U := by
  obtain ⟨C,hc,sub⟩ := (connectivityOfRegion p b α).1 A U adm (touching A U)
    Set.Subset.rfl _ P.polarity
  obtain ⟨e,he,ht⟩ := meet
  have s := independenceAcrossAnnulus_aux_comp _ hc.2 ((exposedLinearForms_aux_split _ _).mp sp)
    ⟨⟨e,hc.1 (sub ht)⟩,sub ht,he⟩
  obtain ⟨u,_,hu⟩ := ht
  obtain ⟨l,hl,hm⟩ := bricksInRectangles_aux_neighbor A.Hc.order hu.1.1
  have h₀ : l ∈ links A.Hc.h \ A.Hc.omitted := ⟨hl,by simp [A.subwall.1]⟩
  have hp : A.Hc.edge l 0 ∈ A.Hc.path l := ⟨h₀,0,A.Hc.positive _ h₀,rfl⟩
  let f : A.R := ⟨_,.inl (Set.mem_iUnion₂.mpr ⟨l,hl,hp⟩)⟩
  have loc : u ∈ A.loc f := .inl ⟨l,hl,hp,hm⟩
  have mem := sub (show f ∈ touching A U.middle from ⟨u,loc,hu⟩)
  exact ⟨l,hl,⟨_,hp,f,@s ⟨f,hc.1 mem⟩ mem,rfl⟩,f,hp,u,loc,mid hu⟩

private theorem apexPieceDiameter_aux_clear (P : Pieces A) (B : Set A.R) (hb : B ∈ P.groups)
    (c : ℝ × ℝ) (fit : ∀ k ∈ Finset.Icc 1 (6 * 130^2 + 3),
        let U := apexPieceDiameter_aux_ring c α k
        Admissible A U ∧ Admissible A U.middle ∧ Admissible A (apexPieceDiameter_aux_gap c α k)) :
    ∃ k ∈ Finset.Icc 1 (6 * 130^2 + 3),
      Disjoint B (touching A (apexPieceDiameter_aux_ring c α k).middle) := by
  let K := Finset.Icc 1 (6 * 130^2 + 3 : ℕ)
  let U := apexPieceDiameter_aux_ring c α
  let D := fun k ↦ touching A (U k)
  let test := fun k ↦ Splits (proj P.U (D k)) (Subtype.val ⁻¹' B)
  have hs : 0 ≤ scale α := by unfold scale; positivity
  have mid (k) : (U k).middle.points A.Hc.h ⊆ (U k).points A.Hc.h := by
    rintro u ⟨⟨hu,hu'⟩,h⟩
    dsimp only [U,apexPieceDiameter_aux_ring,Region.middle] at hu'
    refine ⟨⟨hu,?_⟩,fun hm ↦ h ⟨hu,?_⟩⟩
    · dsimp only [U,apexPieceDiameter_aux_ring]
      linarith
    have lo : ‖coord u - c‖ ≤ 18*k*scale α := hm.2
    change ‖coord u - c‖ ≤ 18*k*scale α +
      (18*k*scale α + 9*scale α - 18*k*scale α)/3
    linarith
  by_contra! none
  have pick : ∀ k ∈ K.filter test, ∃ l ∈ links A.Hc.h,
      (A.Hc.path l ∩ (Subtype.val '' B)).Nonempty ∧
      ∃ e : A.R, e.val ∈ A.Hc.path l ∧ e ∈ D k := by
    intro k hk
    obtain ⟨hk,sp⟩ := Finset.mem_filter.mp hk
    exact apexPieceDiameter_aux_hit P B (U k) (fit k hk).1 (mid k)
      (Set.not_disjoint_iff.mp (none k hk)) sp
  choose! l hl hmeet using pick
  obtain ⟨small,_,few⟩ := P.small B hb
  have card : (K.filter test).card ≤ 6*(13*10)^2 := by
    rw [← Set.ncard_coe_finset]
    apply le_trans _ few
    refine Set.ncard_le_ncard_of_injOn l (fun k hk ↦ ⟨hl k hk,(hmeet k hk).1⟩) ?_
    have diff (i k) (hi : i ∈ K.filter test) (hk : k ∈ K.filter test) (lt : i < k) :
        l i ≠ l k := by
      intro eq
      obtain ⟨e,he,hd⟩ := (hmeet i hi).2
      obtain ⟨f,hf,hf'⟩ := (hmeet k hk).2
      have same : A.loc f = A.loc e := by
        rw [independenceAcrossAnnulus_aux_link A he,independenceAcrossAnnulus_aux_link A hf,eq]
      have h : f ∈ D i := by
        change (A.loc f ∩ (U i).points A.Hc.h).Nonempty
        rw [same]
        exact hd
      exact Set.disjoint_left.mp (apexPieceDiameter_aux_after A c k).2 hf'
        (apexPieceDiameter_aux_before A lt h)
    intro i hi k hk eq
    exact le_antisymm (le_of_not_gt fun lt ↦ diff k i hk hi lt eq.symm)
      (le_of_not_gt fun lt ↦ diff i k hi hk lt eq)
  have bound : (K.filter (fun k ↦ ¬ test k)).card ≤ 2 := by
    have le : conn P.U B ≤ 2 := by
      rcases P.polarity with pol|pol
      · rwa [pol]
      rw [pol,conn_eq,dual_eq,Shared.Binary.cutOrder_dual,← conn_eq]
      exact small
    refine le_trans (apexPieceDiameter_aux_many P.U B D _ (fun _ hk ↦
      (Finset.mem_filter.mp hk).2) ?_) le
    intro k hk S hS
    have sub : S ⊆ inside A (apexPieceDiameter_aux_gap c α k) := by
      intro e he
      obtain ⟨i,lt,h⟩ := Set.mem_iUnion₂.mp (hS he)
      exact apexPieceDiameter_aux_before A lt h
    obtain ⟨out,dis⟩ := apexPieceDiameter_aux_after A c k
    have split := independenceAcrossAnnulus A (apexPieceDiameter_aux_gap c α k)
      rfl (fit k (Finset.mem_filter.mp hk).1).2.2 _ P.polarity
    exact ⟨dis.symm.mono_left sub,apexPieceDiameter_aux_project P.U sub Set.subset_union_left
      (out.trans Set.subset_union_right) dis split⟩
  have total := Finset.card_filter_add_card_filter_not (s := K) test
  have size : K.card = 6*130^2+3 := by rw [Nat.card_Icc]; omega
  omega

private theorem apexPieceDiameter_aux_bound (P : Pieces A) (Y : Set A.R) (hy : Y ∈ P.family)
    (u : Point) (loc : u ∈ A.locations Y)
    (fit : ∀ k ∈ Finset.Icc 1 (6 * 130^2 + 3),
        let U := apexPieceDiameter_aux_ring (coord u) α k
        Admissible A U ∧ Admissible A U.middle ∧
        Admissible A (apexPieceDiameter_aux_gap (coord u) α k)) :
    A.locations Y ⊆ ballSites A.Hc.h (coord u) (theta α / 2) := by
  obtain ⟨e,he,hu⟩ := Set.mem_iUnion₂.mp loc
  have ha : (0 : ℝ) < α := by exact_mod_cast (show 0 < α from A.parameters.2.2)
  rcases show Y ∈ PiecesOf P.U P.groups from hy with ⟨B,hb,sub,hc⟩ | ⟨f,_,rfl⟩
  swap
  · intro v hv
    obtain ⟨g,hg,hm⟩ := Set.mem_iUnion₂.mp hv
    have eq : g = e := (show g = f from hg).trans (show e = f from he).symm
    rw [eq] at hm
    refine ⟨(independenceAcrossAnnulus_aux_sites A e).2 hm,(independenceAcrossAnnulus_aux_size A e v hm u hu).trans ?_⟩
    unfold theta scale
    linarith
  obtain ⟨k,hk,miss⟩ := apexPieceDiameter_aux_clear P B hb (coord u) fit
  let U := (apexPieceDiameter_aux_ring (coord u) α k).middle
  let r : ℝ := 18*k*scale α + (18*k*scale α + 9*scale α - 18*k*scale α)/3
  have hr : U.inner = some r := rfl
  have width : (α : ℝ) ≤ U.outer - r := by
    dsimp [U,r,apexPieceDiameter_aux_ring,Region.middle,scale]
    linarith
  have hs : 0 ≤ scale α := by unfold scale; positivity
  have low : (1 : ℝ) ≤ k := by exact_mod_cast (Finset.mem_Icc.mp hk).1
  have high : (k : ℝ) ≤ 6*130^2+3 := by exact_mod_cast (Finset.mem_Icc.mp hk).2
  have lo : (α : ℝ) ≤ r := by
    have h := mul_le_mul_of_nonneg_right low hs
    unfold r
    unfold scale at h ⊢
    linarith
  have hi : r ≤ theta α / 2 := by
    unfold r theta
    linarith only [hs,mul_le_mul_of_nonneg_right high hs]
  have insideE : e ∈ inside A U := by
    refine ⟨r,hr,fun v hv ↦ ⟨(independenceAcrossAnnulus_aux_sites A e).2 hv,?_⟩⟩
    exact (independenceAcrossAnnulus_aux_size A e v hv u hu).trans lo
  have covers : B ⊆ inside A U ∪ outside A U := by
    intro f hf
    by_cases out : f ∈ outside A U
    · exact .inr out
    obtain ⟨v,hv,hs',close⟩ := Set.not_disjoint_iff.mp out
    have lower : ‖coord v - U.c‖ ≤ r := by
      by_contra h
      apply Set.disjoint_left.mp miss hf
      refine ⟨v,hv,⟨hs',close⟩,?_⟩
      change v ∉ U.inner.elim ∅ (ballSites A.Hc.h U.c)
      rw [hr]
      exact fun h' ↦ h h'.2
    refine .inl ⟨r,hr,fun w hw ↦ ⟨(independenceAcrossAnnulus_aux_sites A f).2 hw,?_⟩⟩
    by_contra h
    have t := dist_triangle (coord w) (coord v) U.c
    simp only [dist_eq_norm] at t
    have outer : ‖coord w - U.c‖ ≤ U.outer := by
      linarith only [t,width,lower,independenceAcrossAnnulus_aux_size A f w hw v hv]
    apply Set.disjoint_left.mp miss hf
    refine ⟨w,hw,⟨(independenceAcrossAnnulus_aux_sites A f).2 hw,outer⟩,?_⟩
    change w ∉ U.inner.elim ∅ (ballSites A.Hc.h U.c)
    rw [hr]
    exact fun h' ↦ h h'.2
  have pol : dual P.U = A.checkV ∨ dual P.U = dual A.checkV := by
    rcases P.polarity with h | h
    · exact .inr (congrArg dual h)
    rw [h,dual_eq,dual_eq,Shared.Binary.dual_dual]
    exact .inl rfl
  have split := independenceAcrossAnnulus A U rfl (fit k hk).2.1 _ pol
  have h := (splitsAndComponents _).1 _ (apexPieceDiameter_aux_subsplit _ covers split) |>.1
  rw [(dualProjectionRank (dual P.U) B).1,dual_eq,dual_eq,Shared.Binary.dual_dual] at h
  have bound := independenceAcrossAnnulus_aux_comp _ hc ((exposedLinearForms_aux_split _ _).mp h)
    ⟨⟨e,sub he⟩,he,insideE⟩
  intro v hv
  obtain ⟨f,hf,hm⟩ := Set.mem_iUnion₂.mp hv
  obtain ⟨s,eq,inc⟩ := (show f ∈ inside A U from @bound ⟨f,sub hf⟩ hf)
  have eq' : s = r := Option.some.inj (eq.symm.trans hr)
  subst s
  exact ⟨(inc hm).1,(inc hm).2.trans hi⟩

end

/-- Theorem 8.14, Claim 6 (Pieces near the center). Under the standing
assumptions through Step 9, for large central walls a piece reaching u in
the quarter-box lies within θ/2 of u and has diameter at most θ. -/
theorem apexPieceDiameter (p b α : ℕ) :
    ∀ᶠ h in Filter.atTop, ∀ (A : Central p b α) (_ : A.Hc.h = h) (P : Pieces A),
      ∀ Y ∈ P.family, ∀ u ∈ box h (1/4), u ∈ A.locations Y →
        A.locations Y ⊆ ballSites h (coord u) (theta α / 2) ∧
        ∀ v ∈ A.locations Y, ∀ w ∈ A.locations Y, ‖coord v - coord w‖ ≤ theta α := by
  filter_upwards [apexPieceDiameter_aux_fit p b α] with h fit
  intro A he P Y hy u hu loc
  subst h
  have bound := apexPieceDiameter_aux_bound P Y hy u loc (fit A rfl u hu)
  refine ⟨bound,fun v hv w hw ↦ ?_⟩
  have t := dist_triangle (coord v) (coord u) (coord w)
  rw [dist_comm (coord u) (coord w)] at t
  simp only [dist_eq_norm] at t
  linarith only [t,(bound hv).2,(bound hw).2]

end GroupOptimization.DeltaModularIP
end
