import GeneralDeltaChallenges.AstraDiskForms
import GeneralDeltaIP.Paper3.KpChargePivot
import GeneralDeltaIP.TerminalLoad.Basic
import GeneralDeltaIP.CliqueWordPlane.Basic
import GeneralDeltaIP.AstraRegular.Components

/-! # Elementary representatives and the image of the pinned subspace -/

set_option autoImplicit false
noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Astra.Disk

open Binary Relations Function Module Clique
open scoped Classical

variable {E : Type} [Fintype E]

private theorem dot_form (V : Space E) (f : V →ₗ[ZMod 2] ZMod 2) :
    ∃ t : Bits E, ∀ x : V, x.val ⬝ᵥ t = f x := by
  obtain ⟨g,hg⟩ := f.exists_extend
  refine ⟨fun i ↦ g (Pi.single i 1),?_⟩
  intro x
  have eq : (∑ i, x.val i • (Pi.single i 1 : Bits E)) = x.val := by
    funext j
    simp [Finset.sum_apply,Pi.single_apply]
  have h := congrArg g eq
  rw [map_sum] at h
  simp only [map_smul,smul_eq_mul] at h
  exact h.trans (DFunLike.congr_fun hg x)

private theorem choose_form (U V : Space E) (c : Component U Set.univ)
    (le : U ≤ V) (dim : finrank (ZMod 2) V ≤ finrank (ZMod 2) U + 2)
    (f : V →ₗ[ZMod 2] ZMod 2) (ne : f ≠ 0) (zero : ∀ x : V, x.val ∈ U → f x = 0) :
    ∃ t, Pair.Elementary (dual U) t ∧ ∀ x : V, x.val ⬝ᵥ t = f x := by
  let F : Bits E →ₗ[ZMod 2] Bits V := LinearMap.pi fun x ↦
    (dotProductBilin (ZMod 2) (ZMod 2)) x.val
  have ker : LinearMap.ker F = dual V := by
    ext t
    rw [LinearMap.mem_ker,mem_dual]
    exact ⟨fun h x hx ↦ congrFun h ⟨x,hx⟩,fun h ↦ funext fun x ↦ h _ x.property⟩
  have rank : finrank (ZMod 2) ((dual U).map F) ≤ 2 := by
    have := finrank_map_add_finrank_inf_ker (dual U) F
    rw [ker, inf_eq_right.mpr (dual_antitone le)] at this
    have := finrank_add_finrank_dual U
    have := finrank_add_finrank_dual V
    linarith!
  obtain ⟨t,ht⟩ := dot_form V f
  have mem : t ∈ dual U := mem_dual.mpr fun x hx ↦ (ht ⟨x,le hx⟩).trans (zero _ hx)
  have nz : F t ≠ 0 := fun h ↦ ne (LinearMap.ext fun x ↦ (ht x).symm.trans (congrFun h x))
  have center : Block.center (dual U) (Set.univ : Set E)ᶜ = dual U := by
    ext z
    simp [Wing.mem_center_iff]
  have aux := exactTrace _ _ (Paper.S3.Kp.Charge.dual_component c) F
  rw [center] at aux
  obtain ⟨w,hw,e⟩ := aux rank (F t) ⟨_,mem,rfl⟩ nz
  exact ⟨w,hw,fun x ↦ (congrFun e x).trans (ht x)⟩

theorem quotientForms : QuotientForms := by
  intro E _ U V c le dim f ne zero exposes
  refine ⟨choose_form U V c le dim f ne zero,?_⟩
  rintro t ⟨ht,read⟩ x
  constructor
  · intro vanish
    have proj : restrictCoords (ZMod 2) (support t) x.val ∈ project U (support t) := by
      rw [← dual_dual (project U _),mem_dual,dual_project]
      intro u hu
      obtain ⟨y,hy,hz,rfl⟩ := mem_sectionSpace.mp hu
      have sub : support y ⊆ support t := by
        intro i hi
        by_contra off
        exact hi (congrFun hz ⟨i,off⟩)
      rw [dotProduct_comm,← dotProduct_restrictCoords _ _ _ hz]
      rcases WordPlane.tiny ht hy sub with rfl|rfl
      · simp
      exact (read x).trans vanish
    obtain ⟨y,hy,eq⟩ := mem_project.mp proj
    refine ⟨⟨x.val-y,V.sub_mem x.property (le hy)⟩, ?_,?_⟩
    · simpa using (show x.val - (x.val-y) ∈ U by rwa [sub_sub_cancel])
    intro i hi
    exact sub_eq_zero.mpr (congrFun eq.symm ⟨i,hi⟩)
  rintro ⟨y,hy,hz⟩
  have h := zero (x-y) hy
  rw [map_sub, sub_eq_zero] at h
  rw [h,← read,dotProduct]
  apply Finset.sum_eq_zero
  intro i _
  by_cases e : t i = 0
  · exact mul_eq_zero_of_right _ e
  exact mul_eq_zero_of_left (hz _ e) _

theorem exposedForms : ExposedForms := ⟨Clique.together,quotientForms⟩

open PairRepair Astra.Regular.Rows

theorem exposedVectors : ExposedVectors := by
  intro E _ U B r rows connected f g fn gn
  obtain ⟨F,hF⟩ := f.exists_extend
  obtain ⟨G,hG⟩ := g.exists_extend
  have act (H : Bits E →ₗ[ZMod 2] ZMod 2) (h : H.comp U.subtype ≠ 0) :
      ∃ x ∈ U, H x ≠ 0 := by
    by_contra! z
    exact h (LinearMap.ext fun x ↦ z _ x.property)
  obtain ⟨x,hx,nz⟩ := act F (hF ▸ fn)
  let S := {e | ∃ i ∈ B, e ∈ support (r i)}
  have unsplit : Astra.Regular.Unsplit B r S :=
    fun i hi ↦ .inl fun _ h ↦ ⟨i,hi,h⟩
  have center : Block.center U Sᶜ = U := by
    apply le_antisymm inf_le_left
    intro y hy
    apply Wing.mem_center_iff.mpr
    refine ⟨hy,?_⟩
    intro e he
    rw [expand rows hy, Finset.sum_apply]
    apply Finset.sum_eq_zero
    intro i hi
    have z : r i e = 0 := not_ne_iff.mp (fun n ↦ he ⟨i,Set.mem_toFinset.mp hi,n⟩)
    simp [z]
  have live : S.Nonempty := by
    by_contra! bad
    apply nz
    have zero : x = 0 := by
      rw [← center] at hx
      exact funext fun i ↦ (Wing.mem_center_iff.mp hx).2 _ (by simp [bad])
    simp [zero]
  have comp : Component U S := by
    apply (part rows).mpr
    refine ⟨live,unsplit,?_⟩
    rintro T sub ⟨t,ht⟩ whole
    obtain ⟨i,hi,ti⟩ := sub ht
    let Q := {i ∈ B | support (r i) ⊆ T}
    have full : Q = B := by
      refine connected Q (fun _ h ↦ h.1) ⟨i,hi,(whole i hi).resolve_right
        (fun h ↦ Set.disjoint_left.mp h ti ht)⟩ ?_
      rintro a ha b hb ⟨j,ja,jb⟩
      exact ⟨hb,(whole b hb).resolve_right (fun h ↦ Set.disjoint_left.mp h jb (ha.2 ja))⟩
    apply Set.Subset.antisymm sub
    rintro e ⟨j,hj,ej⟩
    exact (show j ∈ Q from full.symm ▸ hj).2 ej
  have result := Clique.together U S comp F G
  rw [center] at result
  obtain ⟨z,hz,l,k⟩ := result ⟨x,hx,nz⟩ (act G (hG ▸ gn))
  have one : ∀ a : ZMod 2, a ≠ 0 → a = 1 := by decide
  refine ⟨⟨z,hz.1⟩,?_,?_,fun _ hy sub ↦ WordPlane.tiny hz hy sub⟩
  · rw [← hF]; exact one _ l
  rw [← hG]; exact one _ k

end GroupOptimization.GeneralDeltaIP.Astra.Disk
