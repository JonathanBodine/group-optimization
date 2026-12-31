import GeneralDeltaChallenges.DeviceSplit

/-! # Separating the two marked directions of a binary block -/

namespace GroupOptimization.GeneralDeltaIP.Device

open Function Relations Finset
open scoped Classical

variable {E M C : Type} [Fintype E] {t : E → C} {s : M → C} {Y : Space E}
    {f : Bits E →ₗ[ZMod 2] Bits M}

namespace Listed

private theorem separate (h : Listed t s Y f) {i j : M} (same : s i = s j) (ne : i ≠ j) :
    ∃ x ∈ Y, f x i = 1 ∧ f x j = 0 := by
  have one : ∀ v : ZMod 2, v ≠ 0 → v = 1 := by decide
  obtain ⟨z,hz,nz⟩ := h.live j
  by_contra absent
  have scale (y) (hy : y ∈ Y) : f y i = f y j * f z i := by
    have zero : f (y - f y j • z) j = 0 := by simp [one _ nz]
    have off : f (y - f y j • z) i = 0 :=
      by_contra fun hit ↦ absent ⟨_,Y.sub_mem hy (Y.smul_mem _ hz),one _ hit,zero⟩
    simpa [sub_eq_zero] using off
  obtain ⟨x,hx,nx⟩ := h.live i
  have zi : f z i = 1 := one _ fun zero ↦ nx (by rw [scale x hx,zero,mul_zero])
  exact ne (h.distinct i j same fun y hy ↦ by rw [scale y hy,zi,mul_one])

theorem prescribe (h : Listed t s Y f) {i j : M} (same : s i = s j) (ne : i ≠ j)
    (a b : ZMod 2) : ∃ y ∈ Y, f y i = a ∧ f y j = b := by
  obtain ⟨x,hx,xi,xj⟩ := h.separate same ne
  obtain ⟨z,hz,zj,zi⟩ := h.separate same.symm ne.symm
  exact ⟨_,Y.add_mem (Y.smul_mem a hx) (Y.smul_mem b hz),by simp [xi,zi],by simp [xj,zj]⟩

private theorem localize (h : Listed t s Y f) (A : Set (C × Option M)) (y : Bits E)
    (hy : y ∈ Y) (c : C) :
    ∃ z ∈ Y, Set.EqOn (f z) ((split s ⁻¹' A).indicator (f y)) (s ⁻¹' {c}) := by
  by_cases size : (s ⁻¹' {c}).ncard = 2
  · obtain ⟨i,j,ne,eq⟩ := Set.ncard_eq_two.mp size
    have ci : s i = c := eq.symm.subset (.inl rfl)
    have cj : s j = c := eq.symm.subset (.inr rfl)
    let w := (split s ⁻¹' A).indicator (f y)
    obtain ⟨z,hz,zi,zj⟩ := h.prescribe (ci.trans cj.symm) ne (w i) (w j)
    rw [eq]
    exact ⟨z,hz,by rintro k (rfl|rfl); exact zi; exact zj⟩
  have same (j) (hj : s j = c) : split s j = (c,none) := by simp [split,hj,size]
  by_cases hit : (c,none) ∈ A
  · refine ⟨y,hy,fun j hj ↦ (Set.indicator_of_mem ?_ _).symm⟩
    change split s j ∈ A
    rwa [same j hj]
  refine ⟨0,Y.zero_mem,?_⟩
  intro j hj
  have out : j ∉ split s ⁻¹' A := fun mem ↦ hit ((same j hj) ▸ (show split s j ∈ A from mem))
  rw [map_zero,Set.indicator_of_notMem out,Pi.zero_apply]

theorem split_independent [Fintype C] (h : Listed t s Y f) :
    Clique.Independent (Y.map f) (split s) := by
  rintro A _ ⟨y,hy,rfl⟩
  choose z hz eq using h.localize A y hy
  refine ⟨∑ c, (t ⁻¹' {c}).indicator (z c),Y.sum_mem (fun c _ ↦ h.blocks _ _ (hz c)),?_⟩
  rw [map_sum]
  funext j
  simp only [Finset.sum_apply]
  rw [sum_eq_single_of_mem (s j) (mem_univ _)]
  · rw [h.blockMap _ _ (hz _),Set.indicator_of_mem (show j ∈ s ⁻¹' {s j} from rfl)]
    exact eq (s j) (show j ∈ s ⁻¹' {s j} from rfl)
  intro c _ ne
  rw [h.blockMap _ _ (hz c)]
  exact Set.indicator_of_notMem (show j ∉ s ⁻¹' {c} from ne.symm) _

theorem split_shape (h : Listed t s Y f) (i : C × Option M) :
    Shape (Y.map f) (split s ⁻¹' {i}) := by
  obtain ⟨c,j⟩ := i
  by_cases size : (s ⁻¹' {c}).ncard = 2
  · left
    intro a ha b hb
    change split s a = (c,j) at ha
    change split s b = (c,j) at hb
    have ca : s a = c := congrArg Prod.fst ha
    have cb : s b = c := congrArg Prod.fst hb
    simpa [split,ca,cb,size] using ha.trans hb.symm
  have eq : split s ⁻¹' {(c,j)} = {a ∈ s ⁻¹' {c} | none = j} := by
    ext a
    change split s a = (c,j) ↔ s a = c ∧ none = j
    by_cases same : s a = c <;> simp [split,same,size]
  rw [eq]
  cases j with
  | none =>
    simp
    exact (h.shape c).resolve_right size
  | some j => left; simp

end Listed

theorem splitImage : SplitImage := by
  intro E M C _ _ _ t s Y f listed
  exact ⟨listed.split_independent,listed.split_shape⟩

end GroupOptimization.GeneralDeltaIP.Device
