import GroupOptimization.DeltaModularIP.PlaneTopologyAndFlatWalls.ApexRankTransferHelpers
import GroupOptimization.DeltaModularIP.PlaneTopologyAndFlatWalls.ConnectivityOfRegion

noncomputable section

namespace GroupOptimization.DeltaModularIP

open Module
open scoped Classical
open Function
open PlaneWall

section

variable {p b α p' : ℕ} {A : Central p b α} (P : Pieces A)

theorem apexRegionSupports_aux_nonempty {Y : Set A.R} (hy : Y ∈ P.family) :
    ∃ j, P.piece j = Y := by
  rcases apexDeviceCompression_aux_piece P hy with ⟨e,tag,rfl⟩|⟨i,rfl⟩
  · exact ⟨P.D.coord (.inl ⟨e,tag⟩),by simp [Pieces.piece]⟩
  by_contra! empty
  obtain ⟨B,hb,sub,hc⟩ := apexDeviceCompression_aux_group P i
  obtain ⟨f,hf⟩ := hc.1
  have all := P.connected.2.2 _ (Set.subset_univ _) ⟨f.val,
    show f.val ∈ deviceSet P.D i from hf⟩ (fun x hx ↦ by
      obtain ⟨y,he⟩ := apexDeviceCompression_aux_expose P x hx
      exact (apexRankTransfer_aux_zero P he hy).mpr (fun j eq ↦ (empty j eq).elim))
  have univ : {j | (A.Hc.brick j ∩ Subtype.val '' B).Nonempty} = Set.univ := by
    apply Set.eq_univ_of_forall
    intro j
    let l := mixedBricks_aux_side j 0
    have h := mixedBricks_aux_valid A.Hc A.subwall.1 l
    have hp : A.Hc.edge l.val 0 ∈ A.Hc.path l.val :=
      ⟨h,0,A.Hc.positive _ h,rfl⟩
    let e : A.R := ⟨_,.inl (Set.mem_iUnion₂.mpr ⟨_,h.1,hp⟩)⟩
    exact ⟨_,Set.mem_iUnion₂.mpr ⟨_,⟨l.property,mixedBricks_aux_corner j _,mixedBricks_aux_corner j _⟩,hp⟩,e,sub (by rw [all]; trivial),rfl⟩
  have bound := (P.small _ hb).2.1
  rw [univ,Set.ncard_univ] at bound
  simp only [Brick,Nat.card_prod,Nat.card_fin,← sq] at bound
  have := P.large.2
  omega

theorem apexRegionSupports_aux_cut {W E : Type} (G : PlaneWall.Graph W E) (S : Set E) :
    proj (cut G) S = cutOn G S := by
  unfold proj cutOn cut
  rw [← LinearMap.range_comp]
  rfl

theorem apexRegionSupports_aux_meets (U : Region) (hU : Admissible A U) :
    (∀ Y ∈ P.family, (Y ∩ touching A U.middle).Nonempty → Y ∈ P.regionPieces U) ∧
      ∀ Y ∈ P.regionPieces U, (Y ∩ touching A U).Nonempty := by
  have retain : touching A U ⊆ P.regionLabels U := by
    intro e he
    obtain ⟨Y,hy,hey⟩ := apexRankTransfer_aux_cover P e
    exact ⟨Y,⟨hy,e,hey,he⟩,hey⟩
  obtain ⟨C,hc,sub⟩ := (connectivityOfRegion p b α).1 A U hU _ retain P.U P.polarity
  constructor
  · rintro Y hy ⟨e,he,ht⟩
    exact ⟨hy,C,hc,sub,e,he,sub ht⟩
  rintro Y ⟨hy,D,hd,_,e,he,he'⟩
  obtain ⟨Z,⟨hz,h⟩,hz'⟩ := hd.1 he'
  rwa [apexRankTransfer_aux_unique P hy hz he hz']

theorem apexRegionSupports_aux_bands (α p' : ℕ) (ha : 1 ≤ α) :
    ∀ᶠ h in Filter.atTop, ∀ U ∈ bands h α p',
      U.c = (diskB h).c ∧ U ≠ diskB h ∧ U.middle.c = U.c ∧
      (∃ r, U.middle.inner = some r ∧ scale α ≤ r ∧ (diskB h).outer + theta α ≤ r ∧
        theta α < U.middle.outer - r ∧ 3 * scale α ≤ U.middle.outer - r) ∧
      U.middle.outer ≤ U.outer ∧
      ballSites h U.c (U.outer + theta α) ⊆ box h (1/4) := by
  let n := Nat.choose (Nat.choose p' 2) 2 + 1
  let g := 2 * theta α + 9 * scale α
  let t := 3 * (theta α + 3 * scale α)
  have hp : 0 < (α : ℝ) := by exact_mod_cast (show 0 < α from ha)
  have hs : 0 < scale α := by unfold scale; positivity
  have ht : 0 < theta α := by unfold theta; positivity
  have hg : 0 < g := by unfold g; positivity
  have ht' : 0 < t := by unfold t; positivity
  obtain ⟨N,hN⟩ := exists_nat_gt (100 * (1 + n*g + n*t + theta α))
  filter_upwards [Filter.eventually_ge_atTop N] with h hh
  rintro _ ⟨k,⟨hk,hn⟩,rfl⟩
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hn' : (k : ℝ) ≤ n := by exact_mod_cast hn
  have lower := le_mul_of_one_le_left hg.le hk'
  have kg := mul_le_mul_of_nonneg_right hn' hg.le
  have kt := mul_le_mul_of_nonneg_right hn' ht'.le
  have step : ((k-1 : ℕ) : ℝ) * t = k*t - t := by rw [Nat.cast_sub hk]; simp [sub_mul]
  let R := (diskB h).outer + k * g + (k-1 : ℕ)*t
  let T := (diskB h).outer + k * g + k*t
  have hR : (diskB h).outer + g ≤ R :=
    (add_le_add le_rfl lower).trans (le_add_of_nonneg_right (by positivity))
  have gap : T - R = 3 * (theta α + 3 * scale α) := by
    unfold T R
    rw [step]
    change _ = t
    ring
  have hd : 0 ≤ (diskB h).outer := Nat.cast_nonneg _
  refine ⟨rfl,(fun he ↦ by cases congrArg Region.inner he),rfl,⟨R + (T-R)/3,rfl,?_⟩,?_,?_⟩
  · change scale α ≤ R + (T-R)/3 ∧ (diskB h).outer + theta α ≤ R + (T-R)/3 ∧
      theta α < R + 2*(T-R)/3 - (R + (T-R)/3) ∧
      3*scale α ≤ R + 2*(T-R)/3 - (R + (T-R)/3)
    unfold g at hR
    constructor
    · linarith only [gap,hR,hd,ht,hs]
    constructor
    · linarith only [gap,hR,ht,hs]
    constructor <;> linarith only [gap,hs,ht]
  · change R + 2*(T-R)/3 ≤ T
    linarith only [gap,hs,ht]
  have large : 100 * (1 + n*g + n*t + theta α) < (h : ℝ) :=
    lt_of_lt_of_le hN (by exact_mod_cast hh)
  have div : (diskB h).outer ≤ (h : ℝ) / 100 := by
    simpa [diskB] using (Nat.cast_div_le (α := ℝ) (m := h) (n := 100))
  intro u hu
  have dist : ‖coord u - center h‖ ≤ (1/4)*((h : ℝ)-1)/2 := by
    apply le_trans (show ‖coord u - center h‖ ≤ T + theta α from hu.2)
    unfold T
    linarith only [large,div,kg,kt]
  rw [Prod.norm_def,max_le_iff] at dist
  simp only [Prod.fst_sub,Prod.snd_sub,Real.norm_eq_abs] at dist
  exact ⟨hu.1,by linarith [dist.1,Nat.cast_nonneg (α := ℝ) h],dist.2⟩

end
end GroupOptimization.DeltaModularIP
end
