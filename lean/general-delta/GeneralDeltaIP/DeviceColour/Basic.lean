import GeneralDeltaChallenges.DeviceSplit
import GeneralDeltaIP.DeviceWords.Basic
import GeneralDeltaIP.CliqueTogether.Results

/-! # Distinguishing two marks on an equation component -/

namespace GroupOptimization.GeneralDeltaIP.Device

open Binary Relations Function
open scoped Classical

variable {E M C : Type} [Fintype E] {t : E → C} {s : M → C}
    {Y : Space E} {f : Bits E →ₗ[ZMod 2] Bits M} {i : C} {j k : M} {S : Set E}

namespace Colour

theorem independent (h : Listed t s Y f) : Clique.Independent (equations Y f) t := by
  intro A x hx
  refine mem_dual.mpr fun y hy ↦ ?_
  rw [Words.dot]
  apply mem_dual.mp hx
  refine ⟨h.blocks _ _ hy.1,LinearMap.mem_ker.mpr ?_⟩
  rw [h.blockMap _ y hy.1,LinearMap.mem_ker.mp hy.2]
  simp

theorem inside (h : Listed t s Y f) (comp : Clique.Component (equations Y f) S) :
    ∃ i, S ⊆ t ⁻¹' {i} := by
  obtain ⟨e,he⟩ := comp.1
  let T := t ⁻¹' {t e}
  have closed : Clique.ClosedOn (equations Y f) (S ∩ T) := by
    intro x hx
    have eq : (S ∩ T).indicator x = S.indicator (T.indicator x) := by
      funext a
      by_cases ha : a ∈ S <;> simp [Set.indicator,ha]
    rw [eq]
    exact comp.2.1 _ (independent h {t e} x hx)
  have eq := comp.2.2 _ Set.inter_subset_left ⟨e,he,rfl⟩ closed
  exact ⟨t e,eq.symm.subset.trans Set.inter_subset_right⟩

/-- Distinct live binary readings cannot have comparable kernels. -/
theorem distinguish (h : Listed t s Y f) (same : s j = s k) (ne : j ≠ k) :
    ∃ y ∈ Y, f y j ≠ 0 ∧ f y k = 0 := by
  by_contra no
  have off (z) (hz : z ∈ Y) (zero : f z k = 0) : f z j = 0 :=
    by_contra fun nz ↦ no ⟨z,hz,nz,zero⟩
  obtain ⟨x,hx,live⟩ := h.live j
  have hit : f x k ≠ 0 := fun zero ↦ live (off _ hx zero)
  apply ne
  apply h.distinct _ _ same
  intro z hz
  by_cases zero : f z k = 0
  · exact (off _ hz zero).trans zero.symm
  have one := (by decide : ∀ a b : ZMod 2, a ≠ 0 → b ≠ 0 → a = b)
  have eq := one _ _ zero hit
  have test := off (z-x) (Y.sub_mem hz hx) (by rw [map_sub,Pi.sub_apply,eq,sub_self])
  rw [map_sub,Pi.sub_apply,sub_eq_zero] at test
  exact test.trans (one _ _ live zero)

def Occurs (Y : Space E) (f : Bits E →ₗ[ZMod 2] Bits M) (S : Set E) (j : M) :=
  ∃ x, Pair.Elementary (equations Y f) x ∧ support x ⊆ S ∧ Reads Y f x j

theorem detects (occ : Occurs Y f S j) {y : Bits E} (hy : y ∈ Y) (nz : f y j ≠ 0) :
    ∃ x ∈ Block.center (equations Y f) Sᶜ, dotProductBilin (ZMod 2) (ZMod 2) y x ≠ 0 := by
  obtain ⟨x,hx,sub,eq⟩ := occ
  refine ⟨x,Pair.mem_onSet.mpr ⟨hx.1,sub⟩,?_⟩
  change y ⬝ᵥ x ≠ 0
  rwa [dotProduct_comm,eq y hy]

theorem unique [Fintype M] (h : Listed t s Y f) (comp : Clique.Component (equations Y f) S)
    (sub : S ⊆ t ⁻¹' {i}) (two : (s ⁻¹' {i}).ncard = 2)
    (hj : j ∈ s ⁻¹' {i}) (hk : k ∈ s ⁻¹' {i})
    (oj : Occurs Y f S j) (ok : Occurs Y f S k) : j = k := by
  by_contra ne
  have same : s j = s k := (show s j = i from hj).trans (show s k = i from hk).symm
  obtain ⟨y,hy,ny,yk⟩ := distinguish h same ne
  obtain ⟨z,hz,nz,zj⟩ := distinguish h same.symm (Ne.symm ne)
  obtain ⟨w,hw,a,b⟩ := Clique.together _ _ comp _ _ (detects oj hy ny) (detects ok hz nz)
  change y ⬝ᵥ w ≠ 0 at a
  change z ⬝ᵥ w ≠ 0 at b
  rw [dotProduct_comm] at a b
  rcases h.account i w (Pair.elementary_of_onSet hw) ((Pair.mem_onSet.mp hw.1).2.trans sub)
    with off | ⟨l,hl,eq⟩
  · exact a (off _ hy)
  have le : ({j,k} : Set M) ⊆ s ⁻¹' {i} := Set.insert_subset hj (Set.singleton_subset_iff.mpr hk)
  have full := Set.eq_of_subset_of_ncard_le le (by rw [Set.ncard_pair ne,two])
  rcases (show l = j ∨ l = k from full.symm.subset hl) with rfl | rfl
  · exact b ((eq _ hz).trans zj)
  exact a ((eq _ hy).trans yk)

end Colour

end GroupOptimization.GeneralDeltaIP.Device
