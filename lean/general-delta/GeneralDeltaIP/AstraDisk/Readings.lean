import GeneralDeltaChallenges.AstraDiskReadings

/-! # Linear extension, projection, and the annihilator of attached readings -/

set_option autoImplicit false
noncomputable section
namespace GroupOptimization.GeneralDeltaIP.Astra.Disk
open Matrix

variable {K H E F : Type} [Field K] [Fintype H] [Fintype E] [Fintype F]
  {G : Matrix E H K} {T : Submodule K (F → K)} {P : T →ₗ[K] (H → K)}


variable {X : Type} [AddCommGroup X] [Module K X]

private lemma liftDot (L : X →ₗ[K] (F → K)) (f : X →ₗ[K] K)
    (h : ∀ z, L z = 0 → f z = 0) : ∃ w, ∀ z, w ⬝ᵥ L z = f z := by
  classical
  obtain ⟨s, hs⟩ := L.rangeRestrict.exists_rightInverse_of_surjective (by
    apply LinearMap.range_eq_top.mpr
    rintro ⟨_,x,rfl⟩
    exact ⟨x,rfl⟩)
  obtain ⟨g,hg⟩ := (f.comp s).exists_extend
  obtain ⟨w, rfl⟩ := (dotProductEquiv K F).surjective g
  refine ⟨w, fun z ↦ ?_⟩
  have he : L (s (L.rangeRestrict z)) = L z :=
    congrArg Subtype.val (LinearMap.congr_fun hs (L.rangeRestrict z))
  have hz := h (s (L.rangeRestrict z) - z) (by rw [map_sub,he,sub_self])
  rw [map_sub,sub_eq_zero] at hz
  exact (LinearMap.congr_fun hg (L.rangeRestrict z)).trans hz

private def test (P : T →ₗ[K] (H → K)) (a : H → K) : T →ₗ[K] K where
  toFun z := a ⬝ᵥ P z
  map_add' _ _ := by rw [map_add,dotProduct_add]
  map_smul' _ _ := by simp

private lemma realize (P : T →ₗ[K] (H → K)) (a : H → K) :
    ∃ w, ∀ z : T, w ⬝ᵥ z.val = a ⬝ᵥ P z :=
  liftDot T.subtype (test P a) (fun z h ↦ by
    have he : z = 0 := Subtype.ext h
    rw [he,map_zero])

private def mask (T : Submodule K (F → K)) (S : Set F) : T →ₗ[K] (F → K) where
  toFun z := S.indicator z.val
  map_add' _ _ := by
    ext i
    by_cases h : i ∈ S <;> simp [h]
  map_smul' _ _ := by
    ext i
    by_cases h : i ∈ S <;> simp [h]

private lemma mask_dot (S : Set F) (u w : F → K) :
    S.indicator u ⬝ᵥ w = u ⬝ᵥ S.indicator w := by
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : i ∈ S <;> simp [h]

omit [Fintype F] in
private lemma unmask {S : Set F} {z : F → K} (h : S.indicator z = 0) :
    Sᶜ.indicator z = z := by
  ext i
  by_cases hi : i ∈ S
  · have hz := congrFun h i
    simpa [hi] using hz.symm
  · simp [hi]

omit [Fintype E] in
theorem readingPins [DecidableEq F] : Pins G P := by
  intro B h b hb x w
  have he (i : B) : B.indicator (b i).val = Pi.single i.val 1 := by
    ext j
    by_cases hj : j ∈ B
    · rw [Set.indicator_of_mem hj,hb i ⟨j,hj⟩,Pi.single_apply]
    · have hji : j ≠ i.val := fun e ↦ hj (e.symm ▸ i.property)
      simp [hj,hji]
  constructor
  · rintro ⟨a,ha,hz⟩
    refine ⟨a,ha,fun i ↦ ?_⟩
    simpa only [mask_dot,he,dotProduct_single,mul_one] using hz (b i)
  · rintro ⟨a,ha,hw⟩
    refine ⟨a,ha,?_⟩
    obtain ⟨v,hv⟩ := liftDot (mask T B) (test P a) (by
      intro z hz
      have he : z = 0 := h.1 (by
        funext i
        have hh : B.indicator z.val i.val = 0 := congrFun hz i.val
        exact (Set.indicator_of_mem i.property _).symm.trans hh)
      rw [he,map_zero])
    have hve : ∀ z : T, B.indicator v ⬝ᵥ z.val = a ⬝ᵥ P z := fun z ↦
      (mask_dot B v z.val).trans (hv z)
    have he : B.indicator w = B.indicator v := by
      ext i
      by_cases hi : i ∈ B
      · rw [Set.indicator_of_mem hi,Set.indicator_of_mem hi]
        let j : B := ⟨i,hi⟩
        have hj : B.indicator (b j).val = Pi.single i 1 := he j
        have he := hve (b j)
        rw [mask_dot,hj,dotProduct_single,mul_one] at he
        exact (hw j).trans he.symm
      · simp [hi]
    rw [he]
    exact hve

omit [Fintype E] in
theorem readingDrop : Drop G P := by
  intro Y
  refine ⟨?_,fun x w ↦ ?_⟩
  · intro a ha b hb e
    exact Subtype.ext ((unmask ha).symm.trans (e.trans (unmask hb)))
  constructor
  · rintro ⟨u,⟨a,ha,hz⟩,he⟩
    refine ⟨a,ha,fun z h ↦ ?_⟩
    rw [← he,unmask h,mask_dot,unmask h,hz]
  · rintro ⟨a,ha,hz⟩
    obtain ⟨v,hv⟩ := liftDot (mask T Y) (test P a - test T.subtype (Yᶜ.indicator w)) (by
      intro z h
      change Y.indicator z.val = 0 at h
      have he := hz z h
      rw [unmask h] at he
      exact sub_eq_zero.mpr he.symm)
    refine ⟨Yᶜ.indicator w + Y.indicator v,⟨a,ha,fun z ↦ ?_⟩,?_⟩
    · have he : v ⬝ᵥ Y.indicator z.val = a ⬝ᵥ P z - Yᶜ.indicator w ⬝ᵥ z.val := hv z
      rw [add_dotProduct,mask_dot Y v,he,add_sub_cancel]
    · ext i
      by_cases h : i ∈ Y <;> simp [h]


private lemma ext_dot (v w : H → K) (h : ∀ a, v ⬝ᵥ a = w ⬝ᵥ a) : v = w := by
  classical
  ext i
  simpa only [dotProduct_single,mul_one] using h (Pi.single i 1)

private lemma solveTranspose (hg : Constants G) {v : H → K} (hv : ∑ i, v i = 0) :
    ∃ x, x ᵥ* G = -v := by
  classical
  obtain ⟨x,hx⟩ := liftDot G.mulVecLin (dotProductEquiv K H (-v)) (by
    intro z he
    obtain ⟨c,hc⟩ := hg z he
    change (-v) ⬝ᵥ z = 0
    rw [neg_dotProduct]
    simp [dotProduct,hc,← Finset.sum_mul,hv])
  exact ⟨x,ext_dot _ _ fun a ↦ (dotProduct_mulVec x G a).symm.trans (hx a)⟩

private lemma dualEquation (x : E → K) (y : F → K) :
    Orthogonal G P x y ↔ ∃ z : T, y = z.val ∧ x ᵥ* G = -P z := by
  classical
  constructor
  · intro h
    have hy : y ∈ T := by
      by_contra hn
      obtain ⟨g,hg,ht⟩ := Submodule.exists_le_ker_of_notMem hn
      obtain ⟨w,rfl⟩ := (dotProductEquiv K F).surjective g
      have hv : Attached G P 0 w := by
        refine ⟨0,mulVec_zero _,fun z ↦ ?_⟩
        rw [zero_dotProduct]
        exact ht z.property
      exact hg (show w ⬝ᵥ y = 0 from by simpa using h _ _ hv)
    let z : T := ⟨y,hy⟩
    refine ⟨z,rfl,ext_dot _ _ fun a ↦ ?_⟩
    obtain ⟨w,hw⟩ := realize P a
    have he := h _ _ ⟨a,rfl,hw⟩
    rw [dotProduct_mulVec,show y = z.val from rfl,hw,dotProduct_comm a] at he
    rw [neg_dotProduct]
    exact eq_neg_of_add_eq_zero_left he
  · rintro ⟨z,rfl,hz⟩ _ w ⟨a,rfl,hw⟩
    rw [dotProduct_mulVec,hz,neg_dotProduct,hw,dotProduct_comm a,neg_add_cancel]

theorem readingChart (hg : Constants G) (hp : ∀ z, ∑ i, P z i = 0) : OrthogonalChart G P := by
  refine ⟨dualEquation,fun y v ↦ ?_⟩
  constructor
  · rintro ⟨x,hx,rfl⟩
    obtain ⟨z,rfl,hz⟩ := (dualEquation x _).mp hx
    exact ⟨z,rfl,by rw [hz,neg_neg]⟩
  · rintro ⟨z,rfl,rfl⟩
    obtain ⟨x,hx⟩ := solveTranspose hg (hp z)
    exact ⟨x,(dualEquation _ _).mpr ⟨z,rfl,hx⟩,by rw [hx,neg_neg]⟩

theorem readingParts (hg : Constants G) (hp : ∀ z, ∑ i, P z i = 0) : Parts G P := by
  intro I _ Q h
  constructor
  · intro a w
    constructor
    · intro hw i z hz
      obtain ⟨x,hx⟩ := solveTranspose hg (hp z)
      have he := (dualEquation (P := P) x _).mpr ⟨z,rfl,hx⟩ _ _ hw
      rw [dotProduct_mulVec,hx,neg_dotProduct,dotProduct_comm (P z)] at he
      rw [mask_dot,hz]
      exact (neg_add_eq_zero.mp he).symm
    · intro hw
      refine ⟨a,rfl,fun z ↦ ?_⟩
      obtain ⟨b,rfl,hb⟩ := h z
      change test T.subtype w (∑ i, b i) = test P a (∑ i, b i)
      rw [map_sum,map_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by
        have he := hw i _ (hb i)
        rw [mask_dot,hb] at he
        exact he
  · intro a i
    obtain ⟨w,hw⟩ := realize P a
    exact ⟨w,fun z hz ↦ by rw [mask_dot,hz,hw]⟩

theorem attachedReadings : AttachedReadings := by
  intro K H E F _ _ _ _ _ G T P hg hp
  exact ⟨readingPins,readingDrop,readingChart hg hp,readingParts hg hp⟩

end GroupOptimization.GeneralDeltaIP.Astra.Disk
