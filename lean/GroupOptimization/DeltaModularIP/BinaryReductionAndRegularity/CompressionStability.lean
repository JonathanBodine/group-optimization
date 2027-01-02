import GroupOptimization.DeltaModularIP.BinaryReductionAndRegularity.GraphicReadoutHelpers
import GroupOptimization.DeltaModularIP.Shared.DeviceClique.LimitAndDeviceCliqueUndo
import GroupOptimization.DeltaModularIP.Shared.IntegerProgramming.GridBounds

noncomputable section

namespace GroupOptimization.DeltaModularIP

open Module Matrix Function GroupSFM.Machine
open scoped Classical
open GroupOptimization.DeltaModularIP renaming pin → pinned
open BinaryReduction

variable {E : Type} [Fintype E]

open Shared

section DeviceEncoding

open Relations

variable {X : Type} (D : Compression E X)

omit [Fintype E]

private abbrev compressionStability_aux_free := {e // D.tag e = none}

private abbrev compressionStability_aux_site (i : Fin D.count) := {e // D.tag e = some i}

private abbrev compressionStability_aux_C := compressionStability_aux_free D ⊕ Fin D.count

private abbrev compressionStability_aux_I := compressionStability_aux_free D ⊕ (Fin D.count × Fin 2)

private def compressionStability_aux_t (e : E) : compressionStability_aux_C D :=
  match h : D.tag e with
  | none => .inl ⟨e,h⟩
  | some i => .inr i

private theorem compressionStability_aux_t_free (e : compressionStability_aux_free D) : compressionStability_aux_t D e.val = .inl e := by
  unfold compressionStability_aux_t
  split
  · rfl
  · rename_i h; rw [e.property] at h; contradiction

private theorem compressionStability_aux_t_site (i : Fin D.count) (e : compressionStability_aux_site D i) :
    compressionStability_aux_t D e.val = .inr i := by
  unfold compressionStability_aux_t
  split
  · rename_i h; rw [e.property] at h; contradiction
  · rename_i h; rw [e.property] at h; rw [Option.some.inj h]

private theorem compressionStability_aux_t_pre (i : Fin D.count) :
    compressionStability_aux_t D ⁻¹' {Sum.inr i} = {e | D.tag e = some i} := by
  ext e
  change compressionStability_aux_t D e = .inr i ↔ D.tag e = some i
  unfold compressionStability_aux_t
  split <;> simp_all

private theorem compressionStability_aux_t_single (e : compressionStability_aux_free D) :
    compressionStability_aux_t D ⁻¹' {Sum.inl e} = {e.val} := by
  ext x
  change compressionStability_aux_t D x = .inl e ↔ x = e.val
  refine ⟨?_,by rintro rfl; exact compressionStability_aux_t_free D e⟩
  unfold compressionStability_aux_t
  split
  · exact fun h ↦ congrArg Subtype.val (Sum.inl.inj h)
  · intro h; contradiction

private def compressionStability_aux_u : compressionStability_aux_I D → compressionStability_aux_C D := Sum.map id Prod.fst

private def compressionStability_aux_slice (i : Fin D.count) : Bits (compressionStability_aux_I D) →ₗ[ZMod 2] Bits (Fin 2) :=
  read _ fun j ↦ .inr (i,j)

private def compressionStability_aux_R : Relations.Rel E (compressionStability_aux_I D) where
  carrier := {v | (∀ e : compressionStability_aux_free D, v (.inl e.val) = v (.inr (.inl e))) ∧
    ∀ i, ((fun j ↦ v (.inr (.inr (i,j)))), fun e ↦ v (.inl e.val)) ∈ (D.device i).rel}
  zero_mem' := ⟨fun _ ↦ rfl,fun i ↦ (D.device i).rel.zero_mem⟩
  add_mem' := fun hx hy ↦ ⟨fun e ↦ congrArg₂ (· + ·) (hx.1 e) (hy.1 e),
    fun i ↦ (D.device i).rel.add_mem (hx.2 i) (hy.2 i)⟩
  smul_mem' := fun c _ hx ↦ ⟨fun e ↦ congrArg (c • ·) (hx.1 e),
    fun i ↦ (D.device i).rel.smul_mem c (hx.2 i)⟩

private def compressionStability_aux_join (z : Bits (compressionStability_aux_I D)) (x : ∀ i, Bits (compressionStability_aux_site D i)) (e : E) : ZMod 2 :=
  match h : D.tag e with
  | none => z (.inl ⟨e,h⟩)
  | some i => x i ⟨e,h⟩

private theorem compressionStability_aux_join_free (z : Bits (compressionStability_aux_I D)) (x : ∀ i, Bits (compressionStability_aux_site D i))
    (e : compressionStability_aux_free D) : compressionStability_aux_join D z x e.val = z (.inl e) := by
  unfold compressionStability_aux_join
  split
  · rfl
  · rename_i h; rw [e.property] at h; contradiction

private theorem compressionStability_aux_join_site (z : Bits (compressionStability_aux_I D)) (x : ∀ i, Bits (compressionStability_aux_site D i))
    (i : Fin D.count) (e : compressionStability_aux_site D i) : compressionStability_aux_join D z x e.val = x i e := by
  unfold compressionStability_aux_join
  split
  · rename_i h; rw [e.property] at h; contradiction
  · rename_i h
    have eq := Option.some.inj (e.property.symm.trans h)
    subst i
    rfl

private theorem compressionStability_aux_attain (P : Set E) (z : Bits (compressionStability_aux_I D)) :
    z ∈ Relations.attainable (compressionStability_aux_R D) P ↔
      (∀ e : compressionStability_aux_free D, e.val ∈ P → z (.inl e) = 0) ∧
      ∀ i, ∃ x, (compressionStability_aux_slice D i z,x) ∈ (D.device i).rel ∧
        ∀ e : compressionStability_aux_site D i, e.val ∈ P → x e = 0 := by
  constructor
  · rintro ⟨v,hv,rfl⟩
    obtain ⟨mem,off⟩ := Wing.mem_center_iff.mp hv
    exact ⟨fun e he ↦ (mem.1 e).symm.trans (off _ ⟨_,he,rfl⟩),
      fun i ↦ ⟨_,mem.2 i,fun e he ↦ off _ ⟨_,he,rfl⟩⟩⟩
  · rintro ⟨free,h⟩
    choose x mem off using h
    refine ⟨Sum.elim (compressionStability_aux_join D z x) z,Wing.mem_center_iff.mpr
      ⟨⟨compressionStability_aux_join_free D z x,?_⟩,?_⟩,rfl⟩
    · intro i
      change (compressionStability_aux_slice D i z,fun e : compressionStability_aux_site D i ↦ compressionStability_aux_join D z x e.val) ∈ _
      rw [funext (compressionStability_aux_join_site D z x i)]
      exact mem i
    · rintro _ ⟨e,he,rfl⟩
      change compressionStability_aux_join D z x e = 0
      unfold compressionStability_aux_join
      split
      · exact free _ he
      · exact off _ _ he

private theorem compressionStability_aux_inputs : Device.Inputs (compressionStability_aux_t D) (compressionStability_aux_u D) (compressionStability_aux_R D) := by
  constructor
  · intro S v hv
    let T := Sum.elim (compressionStability_aux_t D) (compressionStability_aux_u D) ⁻¹' S
    constructor
    · intro e
      change T.indicator v (.inl e.val) = T.indicator v (.inr (.inl e))
      by_cases h : Sum.inl e ∈ S <;> simp [Set.indicator,T,compressionStability_aux_u,compressionStability_aux_t_free,h,hv.1 e]
    · intro i
      change ((fun j ↦ T.indicator v (.inr (.inr (i,j)))),
        fun e : compressionStability_aux_site D i ↦ T.indicator v (.inl e.val)) ∈ (D.device i).rel
      by_cases h : Sum.inr i ∈ S
      · simpa [Set.indicator,T,compressionStability_aux_u,compressionStability_aux_t_site,h] using hv.2 i
      · simp only [Set.indicator,T,compressionStability_aux_u,Set.mem_preimage,Sum.elim_inr,Sum.elim_inl,
          Sum.map_inr,compressionStability_aux_t_site,ite_eq_right h]
        exact (D.device i).rel.zero_mem
  · apply top_unique
    intro z _
    choose x hx using fun i ↦ (D.device i).total (compressionStability_aux_slice D i z)
    refine ⟨Sum.elim (compressionStability_aux_join D z x) z,⟨compressionStability_aux_join_free D z x,?_⟩,rfl⟩
    intro i
    change (compressionStability_aux_slice D i z,fun e : compressionStability_aux_site D i ↦ compressionStability_aux_join D z x e.val) ∈ _
    rw [funext (compressionStability_aux_join_site D z x i)]
    exact hx i
  · rintro (e|i)
    · have sub : compressionStability_aux_u D ⁻¹' {Sum.inl e} ⊆ {Sum.inl e} := by
        rintro (x|x) h <;> simp_all [compressionStability_aux_u]
      exact (Set.ncard_le_ncard sub).trans (by simp)
    · have sub : compressionStability_aux_u D ⁻¹' {Sum.inr i} ⊆
          Set.range (fun j : Fin 2 ↦ (Sum.inr (i,j) : compressionStability_aux_I D)) := by
        rintro (x|⟨k,j⟩) h
        · simp [compressionStability_aux_u] at h
        · simp [compressionStability_aux_u] at h
          exact ⟨j,by rw [h]⟩
      apply (Set.ncard_le_ncard sub).trans
      rw [Set.ncard_range_of_injective]
      · simp
      · exact fun a b eq ↦ congrArg Prod.snd (Sum.inr.inj eq)

private theorem compressionStability_aux_attain_site (i : Fin D.count) (P : Set E)
    (sub : P ⊆ compressionStability_aux_t D ⁻¹' {Sum.inr i}) (z : Bits (compressionStability_aux_I D)) :
    z ∈ Relations.attainable (compressionStability_aux_R D) P ↔ ∃ x, (compressionStability_aux_slice D i z,x) ∈ (D.device i).rel ∧
        ∀ e : compressionStability_aux_site D i, e.val ∈ P → x e = 0 := by
  rw [compressionStability_aux_attain]
  refine ⟨fun h ↦ h.2 i,fun h ↦ ⟨?_,?_⟩⟩
  · intro e he
    have eq : compressionStability_aux_t D e.val = .inr i := sub he
    rw [compressionStability_aux_t_free] at eq
    contradiction
  · intro k
    by_cases hk : k = i
    · subst k; exact h
    obtain ⟨x,hx⟩ := (D.device k).total (compressionStability_aux_slice D k z)
    refine ⟨x,hx,fun e he ↦ ?_⟩
    have eq : compressionStability_aux_t D e.val = .inr i := sub he
    rw [compressionStability_aux_t_site] at eq
    exact (hk (Sum.inr.inj eq)).elim

private theorem compressionStability_aux_attain_free (e : compressionStability_aux_free D) (P : Set E)
    (sub : P ⊆ compressionStability_aux_t D ⁻¹' {Sum.inl e}) (z : Bits (compressionStability_aux_I D)) :
    z ∈ Relations.attainable (compressionStability_aux_R D) P ↔ (e.val ∈ P → z (.inl e) = 0) := by
  rw [compressionStability_aux_attain]
  refine ⟨fun h ↦ h.1 e,fun h ↦ ⟨?_,?_⟩⟩
  · intro a ha
    have eq : compressionStability_aux_t D a.val = .inl e := sub ha
    rw [compressionStability_aux_t_free] at eq
    obtain rfl := Sum.inl.inj eq
    exact h ha
  · intro k
    obtain ⟨x,hx⟩ := (D.device k).total (compressionStability_aux_slice D k z)
    refine ⟨x,hx,fun a ha ↦ ?_⟩
    have eq : compressionStability_aux_t D a.val = .inl e := sub ha
    rw [compressionStability_aux_t_site] at eq
    contradiction

private def compressionStability_aux_s (j : X) : compressionStability_aux_C D :=
  Sum.map id Sigma.fst (D.coord.symm j)

private def compressionStability_aux_g (j : X) : Device.Form (compressionStability_aux_I D) :=
  Sum.elim (fun a ↦ LinearMap.proj (.inl a))
    (fun p : Σ i, ↥(D.device i).marks ↦ p.2.val.comp (compressionStability_aux_slice D p.1)) (D.coord.symm j)

private def compressionStability_aux_lift (_i : Fin D.count) : Bits (Fin 2) →ₗ[ZMod 2] Bits (compressionStability_aux_I D) :=
  LinearMap.pi (Sum.elim (fun _ ↦ 0) (fun e ↦ LinearMap.proj e.2))

private theorem compressionStability_aux_cancel (i : Fin D.count) (z : Bits (Fin 2)) :
    compressionStability_aux_slice D i (compressionStability_aux_lift D i z) = z := rfl

private theorem compressionStability_aux_form {I : Type} (a b : Device.Form I)
    (h : ∀ z, a z = 0 ↔ b z = 0) : a = b := by
  ext z
  exact (by decide : ∀ x y : ZMod 2, (x = 0 ↔ y = 0) → x = y) _ _ (h z)

private theorem compressionStability_aux_detect_free (e : compressionStability_aux_free D) (a : Device.Form (compressionStability_aux_I D)) :
    Device.Detected (compressionStability_aux_R D) (compressionStability_aux_t D ⁻¹' {Sum.inl e}) a ↔ a = LinearMap.proj (.inl e) := by
  constructor
  · rintro ⟨ne,P,sub,ker⟩
    have pin : e.val ∈ P := by
      by_contra off
      apply ne
      apply LinearMap.ext
      intro z
      apply LinearMap.mem_ker.mp
      rw [← ker,compressionStability_aux_attain_free D e P sub]
      exact fun h ↦ (off h).elim
    apply compressionStability_aux_form
    intro z
    rw [← LinearMap.mem_ker,← ker,compressionStability_aux_attain_free D e P sub]
    exact ⟨fun h ↦ h pin,fun h _ ↦ h⟩
  · rintro rfl
    refine ⟨?_,_,le_refl _,?_⟩
    · intro zero
      have bad : (1 : ZMod 2) = 0 := DFunLike.congr_fun zero (fun _ ↦ 1)
      exact one_ne_zero bad
    · ext z
      rw [compressionStability_aux_attain_free D e _ (le_refl _)]
      exact ⟨fun h ↦ h (compressionStability_aux_t_free D e),fun h _ ↦ h⟩

private theorem compressionStability_aux_detect_site (i : Fin D.count) (a : Device.Form (compressionStability_aux_I D)) :
    Device.Detected (compressionStability_aux_R D) (compressionStability_aux_t D ⁻¹' {Sum.inr i}) a ↔
      ∃ b : (D.device i).marks, a = b.val.comp (compressionStability_aux_slice D i) := by
  constructor
  · rintro ⟨ne,P,sub,ker⟩
    let b := a.comp (compressionStability_aux_lift D i)
    have eq : a = b.comp (compressionStability_aux_slice D i) := by
      apply compressionStability_aux_form
      intro z
      change a z = 0 ↔ a (compressionStability_aux_lift D i (compressionStability_aux_slice D i z)) = 0
      rw [← LinearMap.mem_ker,← LinearMap.mem_ker,← ker,compressionStability_aux_attain_site D i P sub,
        compressionStability_aux_attain_site D i P sub,compressionStability_aux_cancel]
    refine ⟨⟨b,?_,{e | e.val ∈ P},?_⟩,eq⟩
    · intro h
      apply ne
      rw [eq,h]
      rfl
    · intro z
      change a (compressionStability_aux_lift D i z) = 0 ↔ _
      rw [← LinearMap.mem_ker,← ker,compressionStability_aux_attain_site D i P sub,compressionStability_aux_cancel]
      rfl
  · rintro ⟨b,rfl⟩
    obtain ⟨ne,P,ker⟩ := b.property
    let Q := Subtype.val '' P
    have sub : Q ⊆ compressionStability_aux_t D ⁻¹' {Sum.inr i} := by
      rintro _ ⟨e,_,rfl⟩
      exact compressionStability_aux_t_site D i e
    refine ⟨?_,Q,sub,?_⟩
    · intro h
      exact ne (LinearMap.ext fun z ↦ DFunLike.congr_fun h (compressionStability_aux_lift D i z))
    · ext z
      rw [compressionStability_aux_attain_site D i Q sub,LinearMap.mem_ker,LinearMap.comp_apply,ker]
      simp only [Q,Set.mem_image,Subtype.val_inj,exists_eq_right]

private theorem compressionStability_aux_catalog :
    Device.Catalog (compressionStability_aux_t D) (compressionStability_aux_R D) (compressionStability_aux_s D) (compressionStability_aux_g D) := by
  constructor
  · rintro (e|i) a
    · rw [compressionStability_aux_detect_free]
      constructor
      · rintro rfl
        exact ⟨D.coord (.inl e),by simp [compressionStability_aux_s],by simp [compressionStability_aux_g]⟩
      · rintro ⟨j,hj,rfl⟩
        obtain ⟨u,rfl⟩ := D.coord.surjective j
        cases u <;> simp_all [compressionStability_aux_s,compressionStability_aux_g]
    · rw [compressionStability_aux_detect_site]
      constructor
      · rintro ⟨b,rfl⟩
        exact ⟨D.coord (.inr ⟨i,b⟩),by simp [compressionStability_aux_s],by simp [compressionStability_aux_g]⟩
      · rintro ⟨j,hj,rfl⟩
        obtain ⟨e|⟨k,b⟩,rfl⟩ := D.coord.surjective j
        · simp [compressionStability_aux_s] at hj
        · simp [compressionStability_aux_s] at hj
          subst k
          exact ⟨b,by simp [compressionStability_aux_g]⟩
  · intro j k h eq
    obtain ⟨e|⟨i,b⟩,rfl⟩ := D.coord.surjective j <;>
      obtain ⟨f|⟨l,c⟩,rfl⟩ := D.coord.surjective k <;> simp [compressionStability_aux_s] at h
    · rw [h]
    · subst l
      simp [compressionStability_aux_g] at eq
      have same : b = c := Subtype.ext (LinearMap.ext fun z ↦
        DFunLike.congr_fun eq (compressionStability_aux_lift D i z))
      rw [same]

private theorem compressionStability_aux_rep {V : BinarySpace E} {W : BinarySpace X} (h : D.Realizes V W) :
    W ≤ LinearMap.range (LinearMap.pi (compressionStability_aux_g D)) ∧
    V = Device.feed (compressionStability_aux_R D) (W.comap (LinearMap.pi (compressionStability_aux_g D))) := by
  have readout (y : Bits X) (z : Fin D.count → Bits (Fin 2))
      (hz : ∀ i, ∀ j : (D.device i).marks, y (D.coord (.inr ⟨i,j⟩)) = j.val (z i)) :
      LinearMap.pi (compressionStability_aux_g D) (Sum.elim (fun e ↦ y (D.coord (.inl e)))
        (fun p ↦ z p.1 p.2)) = y := by
    funext j
    obtain ⟨e|⟨i,b⟩,rfl⟩ := D.coord.surjective j
    · simp [compressionStability_aux_g]
    · rw [LinearMap.pi_apply,compressionStability_aux_g,Equiv.symm_apply_apply]
      exact (hz i b).symm
  constructor
  · intro y hy
    choose z hz using h.1 y hy
    exact ⟨_,readout y z hz⟩
  · ext x
    rw [h.2]
    constructor
    · rintro ⟨y,hy,free,localData⟩
      choose z hz marksEq using localData
      let w : Bits (compressionStability_aux_I D) := Sum.elim (fun e ↦ y (D.coord (.inl e))) (fun p ↦ z p.1 p.2)
      refine ⟨Sum.elim x w,⟨⟨fun e ↦ (free e).symm,hz⟩,?_⟩,rfl⟩
      change LinearMap.pi (compressionStability_aux_g D) w ∈ W
      rw [show LinearMap.pi (compressionStability_aux_g D) w = y from readout y z marksEq]
      exact hy
    · rintro ⟨v,⟨hv,hw⟩,rfl⟩
      refine ⟨_,Submodule.mem_comap.mp hw,?_,fun i ↦ ⟨_,hv.2 i,?_⟩⟩
      · intro e
        rw [LinearMap.pi_apply,compressionStability_aux_g,Equiv.symm_apply_apply]
        exact (hv.1 e).symm
      · intro j
        rw [LinearMap.pi_apply,compressionStability_aux_g,Equiv.symm_apply_apply]
        rfl

end DeviceEncoding

section Compress

open Relations

variable {X : Type} (D : Compression E X)

private theorem compressionStability_aux_raw {V : BinarySpace E} {W : BinarySpace X} (h : D.Realizes V W) :
    Device.Compression V W :=
  ⟨compressionStability_aux_I D,compressionStability_aux_C D,inferInstance,inferInstance,_,_,_,_,_,compressionStability_aux_inputs D,compressionStability_aux_catalog D,compressionStability_aux_rep D h⟩

open Shared.Device in
private theorem compressionStability_aux_refine {C : Type} [Fintype C] [Fintype X]
    {t : E → C} {s : X → C} {Y : BinarySpace E} {f : Bits E →ₗ[ZMod 2] Bits X}
    (h : Listed t s Y f) : ∃ t' : E → C × Option X,
      Frame t' (split s) Y f ∧ ∀ e, (t' e).1 = t e := by
  obtain ⟨u,col⟩ := colourWords _ _ _ _ h
  let t' := fun e ↦ (t e,(u e).2)
  have refined : Colour (split s) Y f t' := by
    intro x hx
    obtain ⟨i,si⟩ := hx.one_cell (Colour.independent h)
    obtain ⟨⟨c,sc⟩,rule⟩ := col x hx
    refine ⟨⟨(i,c.2),fun e he ↦ Prod.ext (si he)
      (show (u e).2 = c.2 from congrArg Prod.snd (show u e = c from sc he))⟩,?_⟩
    rcases rule with off | ⟨j,read,sub⟩
    · exact .inl off
    rcases h.account i x hx si with off|⟨k,hk,read'⟩
    · exact .inl off
    have same := h.same (fun y hy ↦ (read' y hy).symm.trans (read y hy))
    subst k
    refine .inr ⟨j,read,fun e he ↦ Prod.ext ?_ ?_⟩
    · exact (show t e = i from si he).trans (show s j = i from hk).symm
    · change (u e).2 = (split s j).2
      exact congrArg Prod.snd (show u e = split s j from sub he)
  obtain ⟨ind,shape⟩ := splitImage _ _ _ _ h
  obtain ⟨blocks,act⟩ := colourBlocks _ _ _ _ refined ind
  refine ⟨t',⟨blocks,act,shape,h.live,fun _ _ _ ↦ h.same,?_⟩,fun _ ↦ rfl⟩
  intro j
  obtain ⟨x,hx,_,read⟩ := h.witness j
  refine ⟨support x,?_,exposeWord _ _ _ _ hx read⟩
  rcases (refined x hx).2 with off | ⟨i,other,sub⟩
  · obtain ⟨y,hy,ne⟩ := h.live j
    exact absurd ((read _ hy).symm.trans (off _ hy)) ne
  have eq : i = j := h.same fun y hy ↦ (other y hy).symm.trans (read y hy)
  exact eq ▸ sub

variable [Fintype X]

private theorem compressionStability_aux_frame {V : BinarySpace E} {W : BinarySpace X} (h : D.Realizes V W) :
    ∃ (t : E → compressionStability_aux_C D × Option X) (s : X → compressionStability_aux_C D × Option X)
      (Y : BinarySpace E) (f : Bits E →ₗ[ZMod 2] Bits X),
      Device.Frame t s Y f ∧ Device.Realizes Y f V ∧ V.map f = W ∧
      ∀ e, (t e).1 = compressionStability_aux_t D e := by
  obtain ⟨le,eq⟩ := compressionStability_aux_rep D h
  obtain ⟨f,list,act,ker⟩ := Device.inputList _ _ _ _ _ (compressionStability_aux_inputs D) (compressionStability_aux_catalog D)
  obtain ⟨t',frame,refines⟩ := compressionStability_aux_refine list
  rw [eq]
  refine ⟨t',_,_,f,frame,Device.realizes_feed _ ker,?_,refines⟩
  rw [(compressionStability_aux_inputs D).map_feed _ act,Submodule.map_comap_eq,inf_eq_right.mpr le]

private theorem compressionStability_aux_subset (U : BinarySpace E) {A B : Set E} (sub : A ⊆ B) :
    dreg (proj U A) ≤ dreg (proj U B) := by
  let f := fun i : A ↦ (⟨i.val,sub i.property⟩ : B)
  have eq : Replication.copies (proj U B) f = proj U A := by
    rw [Replication.copies,proj,← Submodule.map_comp]
    rfl
  rw [← eq]
  exact Replication.regularDistance_copies_le f _

omit [Fintype X] in
private theorem compressionStability_aux_small (V : BinarySpace E) {t : E → compressionStability_aux_C D × Option X}
    (refines : ∀ e, (t e).1 = compressionStability_aux_t D e) (c : compressionStability_aux_C D × Option X) :
    dreg (proj V (t ⁻¹' {c})) ≤ deviceDistance D V + 1 := by
  have sub : t ⁻¹' {c} ⊆ compressionStability_aux_t D ⁻¹' {c.1} :=
    fun e he ↦ (refines e).symm.trans (congrArg Prod.fst (show t e = c from he))
  apply (compressionStability_aux_subset V sub).trans
  rcases c.1 with e | i
  · rw [compressionStability_aux_t_single]
    apply (Binary.regularDistance_le_finrank _).trans
    apply (Submodule.finrank_le _).trans
    rw [finrank_pi]
    simp
  · rw [compressionStability_aux_t_pre]
    apply le_trans _ (Nat.le_succ _)
    exact Finset.le_sup (f := fun j ↦ dreg (proj V {e | D.tag e = some j}))
      (Finset.mem_univ i)

private theorem compressionStability_aux_width {A B : Set E} (V : BinarySpace E) (sub : A ⊆ B) :
    Binary.branchWidth (proj V A) ≤ Binary.branchWidth (proj V B) := by
  let f := fun i : A ↦ (⟨i.val,sub i.property⟩ : B)
  have inj : Injective f := fun _ _ h ↦ Subtype.ext (congrArg (Subtype.val : B → E) h)
  have eq : Replication.copies (proj V B) f = proj V A := by
    rw [Replication.copies,proj,← Submodule.map_comp]
    rfl
  rw [← eq]
  exact (Minor.refl.has.read_inj inj).branchWidth_le

private theorem compressionStability_aux_restore (V : BinarySpace E) (W : BinarySpace X) (h : D.Realizes V W)
    {g : ℕ → ℕ} (mono : Monotone g) (cuts : Device.OnCuts (@Device.Tight) V g)
    (large : ∀ i, 6 * g 2 + 10 ≤ branchWidth (proj V {e | D.tag e ≠ some i})) :
    ∃ (C : Type) (_ : Fintype C) (t : E → C) (s : X → C)
      (Y : BinarySpace E) (f : Bits E →ₗ[ZMod 2] Bits X),
      Device.Frame t s Y f ∧ Device.Realizes Y f V ∧ V.map f = W ∧
      ∀ c, dreg (proj V (t ⁻¹' {c})) ≤ g 2 + 1 := by
  obtain ⟨t,s,Y,f,fr,real,eq,refines⟩ := compressionStability_aux_frame D h
  refine ⟨_,inferInstance,t,s,Y,f,fr,real,eq,fun c ↦ ?_⟩
  let S := t ⁻¹' {c}
  have small := mono (Device.deviceCut t s Y f fr V real c)
  rcases cuts S with low|high
  · exact (low.mono small).near.distance.trans (Nat.le_succ _)
  have sub : S ⊆ compressionStability_aux_t D ⁻¹' {c.1} :=
    fun e he ↦ (refines e).symm.trans (congrArg Prod.fst (show t e = c from he))
  cases hc : c.1 with
  | inl e =>
    rw [hc,compressionStability_aux_t_single] at sub
    apply (compressionStability_aux_subset V sub).trans
    apply (Binary.regularDistance_le_finrank _).trans
    apply (Submodule.finrank_le _).trans
    rw [finrank_pi]
    simp
  | inr i =>
    rw [hc,compressionStability_aux_t_pre] at sub
    have l := large i
    rw [branchWidth_eq] at l
    have inc : {e | D.tag e ≠ some i} ⊆ Sᶜ := fun e he h ↦ he (sub h)
    have bad := (l.trans (compressionStability_aux_width V inc)).trans (Device.productWidth _ _ (high.mono small).near)
    omega

omit [Fintype E] in
private theorem compressionStability_aux_clique (U : BinarySpace E) (n : ℕ) :
    CoordinateMinor U (cliqueCut n) ↔ HasMinor U (Clique.gradient n) := by
  have eq : cliqueCut n = Clique.gradient n := by
    unfold cliqueCut Clique.gradient
    congr 1
    apply LinearMap.ext
    intro x
    funext i
    exact (CharTwo.sub_eq_add (x i.val.1) (x i.val.2)).symm
  rw [eq,coordinateMinor_iff_hasMinor]

private theorem compressionStability_aux_smaller {m n : ℕ} (h : n ≤ m) :
    HasMinor (Clique.gradient m) (Clique.gradient n) := by
  let a := Fin.castLE h
  have inj : Injective a := fun i j e ↦ Fin.ext (congrArg (Fin.val (n := m)) e)
  let f : Clique.Edge n → Clique.Edge m :=
    fun e ↦ ⟨(a e.val.1,a e.val.2), e.property⟩
  have fi : Injective f := fun _ _ e ↦ Subtype.ext
    (Prod.ext (inj (congrArg (fun x ↦ x.val.1) e)) (inj (congrArg (fun x ↦ x.val.2) e)))
  have eq : Replication.copies (Clique.gradient m) f = Clique.gradient n := by
    ext x
    constructor
    · rintro ⟨_,⟨p,rfl⟩,rfl⟩
      exact ⟨p ∘ a,rfl⟩
    · rintro ⟨p,rfl⟩
      refine ⟨_,⟨extend a p 0,rfl⟩,?_⟩
      funext i
      change extend a p 0 (a i.val.1) - extend a p 0 (a i.val.2) = p i.val.1 - p i.val.2
      rw [inj.extend_apply,inj.extend_apply]
  rw [← eq]
  exact Minor.refl.has.read_inj fi

open DeviceClique in
private theorem compressionStability_aux_pull (n : ℕ) (hn : 3 ≤ n) :
    ∃ m, ∀ {E X : Type} [Fintype E] [Fintype X] (U : BinarySpace E) (W : BinarySpace X),
      Device.Compression U W →
      (HasMinor W (Clique.gradient m) → HasMinor U (Clique.gradient n)) ∧
      (HasMinor (Binary.dual W) (Clique.gradient m) → HasMinor (Binary.dual U) (Clique.gradient n)) := by
  obtain ⟨m,h⟩ := chooseThin n
  obtain ⟨live,co⟩ := gradientActive n hn
  refine ⟨m,?_⟩
  intro E X _ _ U W device
  obtain ⟨C,_,t,s,Y,f,fr,real,rfl⟩ := Device.normalize U W device
  obtain ⟨I,_,r,P,l,ap,ev,inj,dis,eq⟩ := Device.extract t s Y f fr U real
  have base := Survivor.minor (U := U) (q := l) (P := P) ⟨inj,dis.symm,eq⟩
  constructor
  · intro big
    obtain ⟨q,Q,spec,thin⟩ := h _ r _ ap big
    exact base.trans (recover _ _ _ _ r _ ap ev spec thin live)
  · intro big
    obtain ⟨q,Q,spec,thin⟩ := h _ r _ ap big
    have raw : Survivor (Binary.dual (U.map f)) q Q (Clique.gradient n) := spec
    have opp := raw.opposite
    rw [Binary.dual_dual] at opp
    have both := (recover _ _ _ _ r _ ap ev opp thin co).dual
    rw [Binary.dual_dual] at both
    exact base.dual.trans both

end Compress

section Stability

open Filter Shared.Device

variable {A B : ℕ → Type} [∀ i, Fintype (A i)] [∀ i, Fintype (B i)]
  (U Y : ∀ i, BinarySpace (A i)) (W : ∀ i, BinarySpace (B i))

private theorem compressionStability_aux_round (pol : ∀ i, Polarity (U i) (Y i))
    (round : CompressionRound Y W) {k : ℕ} (flags : ∀ i, layers (U i) ≤ k)
    {g : ℕ → ℕ} (mono : Monotone g) (cuts : ∀ i, OnCuts (@Tight) (U i) g)
    (far : Tendsto (fun i ↦ dreg (U i)) atTop atTop) :
    ∃ h : ℕ, (∀ i a, h ≤ a → Step (U i) (W i) a) ∧
      (∀ i, layers (W i) ≤ k + 2*h) ∧ Tendsto (fun i ↦ dreg (W i)) atTop atTop := by
  obtain ⟨h,Z,D,data,outside⟩ := round
  have step (i a) (le : h ≤ a) : Step (U i) (W i) a :=
    singleStep _ _ _ _ _ (pol i) ((data i).1.trans le) (compressionStability_aux_raw (D i) (data i).2)
  have edited (i) := (pol i).flags (h := h) (data i).1 (flags i)
  refine ⟨h,step,?_,?_⟩
  · intro i
    obtain ⟨t,s,T,f,fr,real,eq,_⟩ := compressionStability_aux_frame (D i) (data i).2
    rw [← eq]
    exact (compressionFlags _ _ _ _ fr _ real).trans (edited i)
  · apply tendsto_atTop.mpr
    intro a
    obtain ⟨b,bound⟩ := restore (k+2*h) a (moved g h 2 + 1)
    obtain ⟨N,large⟩ := outside (6*moved g h 2 + 10)
    filter_upwards [eventually_ge_atTop N,tendsto_atTop.mp far (h+b+1)] with i hi big
    by_contra! low
    have control := rankEdit _ _ _ g h mono (cuts i) (pol i) (data i).1
    obtain ⟨C,_,t,s,T,f,fr,real,eq,cost⟩ := compressionStability_aux_restore (D i) (Z i) (W i)
      (data i).2 (moved_mono mono h) control (large i hi)
    rw [← eq] at low
    have upper : dreg (U i) ≤ h + b := (pol i).restore (data i).1
      (bound _ _ _ _ fr _ real (edited i) low.le cost)
    omega

omit [∀ i, Fintype (A i)] in
private theorem compressionStability_aux_exclude (far : Tendsto (fun i ↦ dreg (U i)) atTop atTop)
    (test : ∀ a : ℕ, ∃ p b h : ℕ, a ≤ h ∧ ∀ i, WidthJoin (W i) h b → dreg (U i) ≤ p) :
    ExcludesAmalgams W := by
  intro a
  obtain ⟨p,b,h,le,test⟩ := test a
  obtain ⟨N,late⟩ := eventually_atTop.mp (tendsto_atTop.mp far (p+1))
  refine ⟨max b ((Finset.range N).sup (fun i ↦ Nat.card (B i))),?_⟩
  intro i S J join edit
  rw [branchWidth_eq, branchWidth_eq]
  by_cases small : i < N
  · apply le_trans (min_le_left _ _)
    apply le_trans (Binary.branchWidth_le_card _)
    exact (Nat.card_le_card_of_injective Subtype.val Subtype.val_injective).trans
      ((Finset.le_sup (f := fun i ↦ Nat.card (B i)) (Finset.mem_range.mpr small)).trans
        (le_max_right _ _))
  apply le_trans _ (le_max_left _ _)
  by_contra! wide
  replace wide := lt_min_iff.mp wide
  have bad : WidthJoin (W i) h b := by
    rcases edit with d | d
    · exact ⟨_,J,S,.inl rfl,d.trans le,join,wide.1,wide.2⟩
    · exact ⟨_,J,S,.inr rfl,d.trans le,join,wide.1,wide.2⟩
  exact (Nat.not_succ_le_self p) ((late i (le_of_not_gt small)).trans (test i bad))

end Stability

/-- Theorem 6.11 (Compression stability). Compression preserves the layer bound and
controls restoration of regularity. In each round the compressed spaces have bounded
layer numbers and diverging distance to regularity. Neither polarity stays within
bounded distance of graphic amalgams across cuts where both shore projections of
the compressed space have diverging branch-width. Large clique minors transfer
across edits and back through compression. -/
theorem compressionStability :
    (∃ B : ℕ → ℕ → ℕ → ℕ, ∀ {E X : Type} [Fintype E] [Fintype X]
      (V : BinarySpace E) (W : BinarySpace X) (D : Compression E X), D.Realizes V W →
      layers W ≤ layers V ∧ dreg V ≤ B (layers V) (dreg W) (deviceDistance D V)) ∧
    (∀ {E X Y : ℕ → Type} [∀ i, Fintype (E i)] [∀ i, Fintype (X i)] [∀ i, Fintype (Y i)]
      (V : ∀ i, BinarySpace (E i)) (W₁ Y₁ : ∀ i, BinarySpace (X i)) (W₂ : ∀ i, BinarySpace (Y i))
      (k : ℕ) (s : ℕ → ℕ), Monotone s → (∀ i, layers (V i) ≤ k) →
      Filter.Tendsto (fun i ↦ dreg (V i)) Filter.atTop Filter.atTop →
      (∀ i (S : Set (E i)), min S.ncard Sᶜ.ncard ≤ s (conn (V i) S)) →
      CompressionRound V W₁ → (∀ i, Y₁ i = W₁ i ∨ Y₁ i = dual (W₁ i)) →
      CompressionRound Y₁ W₂ →
        StableSequence W₁ ∧ StableSequence W₂ ∧
        (∀ c : ℕ, ∃ r : ℕ, ∀ i (S : Set (X i)), conn (W₁ i) S ≤ c →
          min (finrank (ZMod 2) (proj (W₁ i) S)) (finrank (ZMod 2) (proj (W₁ i) Sᶜ)) ≤ r) ∧
        (∀ c : ℕ, ∃ w : ℕ, ∀ i (S : Set (Y i)), conn (W₂ i) S ≤ c →
          min (branchWidth (proj (W₂ i) S)) (branchWidth (proj (W₂ i) Sᶜ)) ≤ w)) ∧
    (∀ b n : ℕ, 3 ≤ n → ∃ m : ℕ,
      (∀ {E : Type} [Fintype E] (V V' : BinarySpace E), dist V V' ≤ b →
        (CoordinateMinor V (cliqueCut m) → CoordinateMinor V' (cliqueCut n)) ∧
        (ExcludesClique V n → ExcludesClique V' m)) ∧
      (∀ {E X : Type} [Fintype E] [Fintype X] (V : BinarySpace E) (W : BinarySpace X)
        (D : Compression E X), D.Realizes V W →
        (CoordinateMinor W (cliqueCut m) → CoordinateMinor V (cliqueCut n)) ∧
        (CoordinateMinor (dual W) (cliqueCut m) → CoordinateMinor (dual V) (cliqueCut n)) ∧
        (ExcludesClique V n → ExcludesClique W m))) := by
  refine ⟨?_,?_,?_⟩
  · choose B bound using Device.restore
    refine ⟨fun k h a ↦ B k h (a+1),?_⟩
    intro E X _ _ V W D h
    obtain ⟨t,s,Y,f,fr,real,rfl,refines⟩ := compressionStability_aux_frame D h
    exact ⟨Device.compressionFlags _ _ _ _ fr _ real,
      bound _ _ _ t s Y f fr V real le_rfl le_rfl (compressionStability_aux_small D V refines)⟩
  · intro E X Y _ _ _ V W₁ Y₁ W₂ k s mono flags far size firstRound pol secondRound
    have control (i) : Minimum.Controlled (V i) s := fun S ↦ by
      simpa only [Nat.card_coe_set_eq,conn_eq] using size i S
    have tight (i) : Device.OnCuts (@Device.Tight) (V i) s := by
      have dim (S : Set (E i)) : finrank (ZMod 2) (proj (V i) S) ≤ Nat.card S := by
        apply (Submodule.finrank_le _).trans
        rw [finrank_pi,Nat.card_eq_fintype_card]
      intro S
      exact (min_le_iff.mp (control i S)).imp (fun h ↦ Or.inl ((dim _).trans h))
        (fun h ↦ Or.inl ((dim _).trans h))
    obtain ⟨h₁,step₁,k₁,far₁⟩ := compressionStability_aux_round V V W₁ (fun _ ↦ .inl rfl)
      firstRound flags mono tight far
    have next (i) := (Device.first k h₁ s mono (V i) (W₁ i) (flags i) (control i)
      (step₁ i _ le_rfl)).2
    obtain ⟨h₂,step₂,k₂,far₂⟩ := compressionStability_aux_round W₁ Y₁ W₂ pol secondRound k₁
      (Device.budget_mono mono h₁) next far₁
    let h := max h₁ h₂
    refine ⟨⟨⟨_,k₁⟩,far₁,compressionStability_aux_exclude V W₁ far ?_⟩,⟨⟨_,k₂⟩,far₂,compressionStability_aux_exclude V W₂ far ?_⟩,?_,?_⟩
    · intro a
      obtain ⟨p,b,bound⟩ := Device.oneCompression k (max a h₁) s mono
      exact ⟨p,b,_,le_max_left _ _,fun i ↦ bound _ _ (flags i) (control i)
        (step₁ i _ (le_max_right _ _))⟩
    · intro a
      obtain ⟨p,b,bound⟩ := Device.twoCompressions k (max a h) s mono
      exact ⟨p,b,_,le_max_left _ _,fun i ↦ bound _ _ _ (flags i) (control i)
        (step₁ i _ ((le_max_left _ _).trans (le_max_right _ _)))
        (step₂ i _ ((le_max_right _ _).trans (le_max_right _ _)))⟩
    · intro c
      refine ⟨Device.budget s h₁ c,fun i S low ↦ ?_⟩
      rw [conn_eq] at low
      exact (Device.firstRank h₁ s mono _ _ (control i) (step₁ i _ le_rfl) S).trans
        (Device.budget_mono mono h₁ low)
    · intro c
      refine ⟨6 * Device.budget (Device.budget s h) h c + 9, fun i S low ↦ ?_⟩
      rw [branchWidth_eq,branchWidth_eq]
      rw [conn_eq] at low
      exact (Device.secondWidth h s mono _ _ _ (control i)
        (step₁ i h (le_max_left _ _)) (step₂ i h (le_max_right _ _)) S).trans
        (Nat.add_le_add_right (Nat.mul_le_mul_left _
          (Device.budget_mono (Device.budget_mono mono h) h low)) _)
  · intro b n hn
    obtain ⟨m,pull⟩ := compressionStability_aux_pull n hn
    let N := max m ((2*b+1)*n)
    have edit {I : Type} [Fintype I] (U W : BinarySpace I) (d : dist U W ≤ b)
        (big : CoordinateMinor U (cliqueCut N)) : CoordinateMinor W (cliqueCut n) :=
      (compressionStability_aux_clique W n).mpr (RationalWall.nearClique U W n b d
        (((compressionStability_aux_clique U N).mp big).trans (compressionStability_aux_smaller (le_max_right _ _))))
    refine ⟨N,?_,?_⟩
    · intro E _ V W d
      have back : dist W V ≤ b := (Binary.distance_comm W V).trans_le d
      have dualBack : dist (dual W) (dual V) ≤ b := (Binary.distance_dual W V).trans_le back
      exact ⟨edit V W d,fun h ↦ ⟨fun big ↦ h.1 (edit W V back big),
        fun big ↦ h.2 (edit _ _ dualBack big)⟩⟩
    · intro E X _ _ U W D h
      obtain ⟨pr,co⟩ := pull U W (compressionStability_aux_raw D h)
      have small := compressionStability_aux_smaller (show m ≤ N from le_max_left _ _)
      have p : CoordinateMinor W (cliqueCut N) → CoordinateMinor U (cliqueCut n) :=
        fun big ↦ (compressionStability_aux_clique _ _).mpr (pr (((compressionStability_aux_clique _ _).mp big).trans small))
      have q : CoordinateMinor (dual W) (cliqueCut N) → CoordinateMinor (dual U) (cliqueCut n) :=
        fun big ↦ (compressionStability_aux_clique _ _).mpr (co (((compressionStability_aux_clique _ _).mp big).trans small))
      exact ⟨p,q,fun h ↦ ⟨mt p h.1,mt q h.2⟩⟩

end GroupOptimization.DeltaModularIP
end
