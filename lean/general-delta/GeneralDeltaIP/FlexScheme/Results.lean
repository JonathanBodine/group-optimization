import GeneralDeltaIP.FlexScheme.Options
import GeneralDeltaIP.GainInterior.Results
import GeneralDeltaIP.KeepGain.Results

/-! # Uniform reduction of exceptional pinning steps

Dilate to a point with an interior margin on its new support. Choose
the dilation large enough both to undo a local modification at the
requested load and to invoke small deletion at the next recursive load.
-/

namespace GroupOptimization.GeneralDeltaIP.Terrain

open Finset Matrix Gain
open scoped Classical

variable {N n k h r a t b c d q : ℕ} {δ H ε m : ℝ}
    {T : Matrix (Fin h) (Fin N) ℤ} {W : Matrix (Fin r) (Fin N) ℤ}
    {U : Matrix (Fin k) (Fin n) ℤ} {p : Fin r → ℤ}

private theorem rescaled {z : Fin N → ℝ}
    (hm : 0 < m) (bound : H ≤ ε*m) (load : Load z H)
    (ker : realMatrix T *ᵥ z = 0) (gain : realMatrix W *ᵥ z = m • realGain p) :
    Leveled T W p ε (m⁻¹ • z) := by
  refine ⟨fun i ↦ ?_,?_,?_⟩
  · rw [Pi.smul_apply,smul_eq_mul,inv_mul_eq_div]
    exact ⟨div_nonneg (load i).1 hm.le,(div_le_iff₀ hm).mpr ((load i).2.trans bound)⟩
  · rw [mulVec_smul,ker,smul_zero]
  rw [mulVec_smul,gain,inv_smul_smul₀ hm.ne']

private theorem query {F S : Finset (Fin n)} (scheme : Scheme U t b c δ H q F)
    (sub : S ⊆ F) :
    Options U S t b δ H ∨ ∃ l Z, q = l+1 ∧ Z.card ≤ c ∧ Scheme U t b c δ H l (S \ Z) := by
  cases q with
  | zero => exact .inl (scheme S sub)
  | succ l =>
    rcases scheme S sub with done|⟨Z,size,next⟩
    · exact .inl done
    exact .inr ⟨l,Z,rfl,size,next⟩

private def Solves (a d t b c q : ℕ) (H ε δ : ℝ) : Prop :=
  ∀ {N n h k r : ℕ} (T : Matrix (Fin h) (Fin N) ℤ) (W : Matrix (Fin r) (Fin N) ℤ)
    (U : Matrix (Fin k) (Fin n) ℤ) (e : Fin n → Fin N),
    r ≤ a → Gain.Frame T W d → Component T U e →
    ∀ B, Scheme U t b c (margin d) H q B →
    ∀ p x, On B (x ∘ e) → Leveled T W p δ x →
      ∃ y, Leveled T W p ε y ∧ Within y x ∧ Roundable U (y ∘ e)

theorem schemeFlex : SchemeFlex := by
  rintro P q a d ⟨H,b,large,schemes⟩ ε pos
  have hH : 0 < H := zero_lt_one.trans_le large
  obtain ⟨t,keep⟩ := keepGain a b (margin d) H (margin_pos d)
    ((margin_le d).trans (by norm_num)) large
  obtain ⟨c,init⟩ := schemes t
  have step (j : ℕ) (η : ℝ) (hη : 0 < η)
      (prev : ∀ l, j = l+1 → Solves a d t b c l H ε η) :
      ∃ δ, 0 < δ ∧ Solves a d t b c j H ε δ := by
    obtain ⟨ρ,hρ,delete⟩ := smallDeletion d c η hη
    obtain ⟨δ,hδ,dilate⟩ := gainInterior d (min (ε/H) ρ) (lt_min (div_pos pos hH) hρ)
    refine ⟨δ,hδ,?_⟩
    intro N n h k r T W U e rank frame comp B scheme p x old load
    obtain ⟨m,z,hm,scale,sub,box,ker,gain⟩ := dilate T W frame p x load
    let F := univ.filter fun v ↦ z v ≠ 0
    have supp : On F z := fun v hv ↦ by simpa [F] using hv
    have inside (v) (hv : v ∈ F) : 2*margin d ≤ z v ∧ z v ≤ 1/2 :=
      (box v).resolve_left (mem_filter.mp hv).2
    have allowed : positions e F ⊆ B := by
      intro i hi
      by_contra miss
      exact (mem_filter.mp (mem_filter.mp hi).2).2 (sub _ (old i miss))
    rcases query scheme allowed with options|⟨l,Z,eq,size,next⟩
    · obtain ⟨S,A,overlap,mods,round⟩ := globalOptions T U e F _ _ comp
        (margin_pos d) large options
      obtain ⟨i,y,onS,small,yt,yw⟩ := keep T W F S A rank overlap mods z supp inside ker
      have enough := scale.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) hm.le)
      rw [div_mul_eq_mul_div,le_div_iff₀ hH,one_mul] at enough
      refine ⟨_,rescaled hm enough small yt (yw.trans gain),?_,round i _ ?_⟩
      · intro v hv
        have off : v ∉ F := fun mem ↦ (mem_filter.mp mem).2 (sub v hv)
        simp [onS v (fun mem ↦ off ((mods i).1 mem))]
      intro v hv
      simp [onS v hv]
    -- Return to the original integral gain before deleting the exceptional coordinates.
    have enough := scale.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) hm.le)
    have unit : Load z 1 := by
      intro v
      rcases box v with zero|⟨lo,hi⟩
      · simp [zero]
      constructor <;> linarith [margin_pos d]
    obtain ⟨small,zt,zw⟩ := rescaled hm enough unit ker gain
    have onF : On F (m⁻¹ • z) := fun v hv ↦ by simp [supp v hv]
    have reading : realMatrix W *ᵥ (m⁻¹ • z) = ((1 : ℕ) : ℝ) • realGain p := by simpa using zw
    obtain ⟨y,hy,low,values⟩ := delete _ frame.joint F (Z.image e)
      (card_image_le.trans size) _ _ onF small (stacked_reading zt reading)
    obtain ⟨yt,yw⟩ := split_reading values
    have localY : On (positions e F \ Z) (y ∘ e) := by
      intro i hi
      apply hy
      intro mem
      obtain ⟨live,free⟩ := mem_sdiff.mp mem
      exact hi (mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _,live⟩,
        fun hit ↦ free (mem_image_of_mem e hit)⟩)
    obtain ⟨w,final,within,round⟩ := prev l eq T W U e rank frame comp _ next p y localY
      ⟨low,yt,by simpa using yw⟩
    refine ⟨w,final,fun v hv ↦ within v (hy v ?_),round⟩
    exact fun mem ↦ (mem_filter.mp (mem_sdiff.mp mem).1).2 (sub v hv)
  have run (j : ℕ) : ∃ δ, 0 < δ ∧ Solves a d t b c j H ε δ := by
    induction j with
    | zero => exact step 0 1 zero_lt_one (by simp)
    | succ j ih =>
      obtain ⟨η,hη,prev⟩ := ih
      apply step (j+1) η hη
      intro l eq
      exact Nat.succ.inj eq ▸ prev
  obtain ⟨δ,hδ,solve⟩ := run q
  refine ⟨δ,hδ,?_⟩
  intro N n h k r T W U e rank frame comp fit p x load
  exact solve T W U e rank frame comp _ (init U fit) p x
    (fun i miss ↦ (miss (mem_univ i)).elim) load

end GroupOptimization.GeneralDeltaIP.Terrain
