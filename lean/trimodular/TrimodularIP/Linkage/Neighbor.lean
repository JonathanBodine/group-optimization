import TrimodularIP.Linkage.Triple

/-! # Adjacent descending rays by projection along the first direction -/

set_option autoImplicit false
noncomputable section

namespace GroupOptimization.TrimodularIP.Linkage

open Circuits Representatives Sites Sites.Projection Matrix Finset Function
open scoped Classical

variable {ι κ τ : Type} [Fintype ι] {n : ℕ} {D : Matrix ι (Fin n) ℤ}
  {F : Matrix κ (Fin n) ℝ} {γ r : Fin n → ℤ} {I J S T : Finset ι}
  {x y z d : Fin n → ℝ} {i j a b : ι} {P c : Form n}

variable {k l m : κ} {v e w : Fin n → ℝ} {Q : Form n}

def Along (D : Matrix ι (Fin n) ℤ) (I : Finset ι) (x d w : Fin n → ℝ) :=
  ∀ y ∈ Projection.kernel D I,
    (∀ i, position D i x = 0 → position D i d = 0 → position D i w = 0 →
      position D i y = 0) → ∃ a b : ℝ, y = a • d + b • w

structure Neighbor (D : Matrix ι (Fin n) ℤ) (I : Finset ι) (x d w : Fin n → ℝ) : Prop where
  first : Turn D I x d
  second : Turn D I x w
  plane : Along D I x d w
  left : ∃ i, position D i x = 0 ∧ 0 < position D i d ∧ position D i w = 0
  right : ∃ j, position D j x = 0 ∧ position D j d = 0 ∧ position D j w = 1

theorem Turn.project (hd : Turn D I x d) (he : Turn D I x e)
    (hq : Q d = 0) (hn : Q e < 0) :
    ∃ w ∈ Projection.kernel D I, Q w < 0 ∧ Along D I x d w ∧
      (∃ i, position D i x = 0 ∧ position D i d = 0 ∧ position D i w = 1) ∧
      ∀ i, position D i x = 0 → position D i d = 0 →
        0 ≤ position D i w ∧ (position D i e = 0 → position D i w = 0) := by
  obtain ⟨j,hj,hjd⟩ := hd.active
  let Z := {i | position D i x = 0 ∧ position D i d = 0}
  let A := {i | i ∈ Z ∧ position D i e = 0}
  let V := Projection.kernel D I ⊓ vanishing D A ⊓ LinearMap.ker (position D j)
  let R : (Fin n → ℝ) →ₗ[ℝ] (Z → ℝ) := LinearMap.pi fun i ↦ -position D i.val
  have hinj : ∀ y ∈ V, R y = 0 → y = 0 := by
    intro y hy hr
    obtain ⟨t,rfl⟩ := hd.line y hy.1.1 fun i hi hi' ↦
      neg_eq_zero.mp (congrFun hr (⟨i,hi,hi'⟩ : Z))
    have ht : position D j (t • d) = 0 := hy.2
    simp [hjd] at ht
    simp [ht]
  let f := fun y ↦ y - position D j y • d
  have hf (y) (i : ι) (hi : i ∈ Z) : position D i (f y) = position D i y := by
    simp [f,hi.2]
  have hv (y) (hy : y ∈ Projection.kernel D I) (hz : ∀ i ∈ A, position D i y = 0) : f y ∈ V :=
    ⟨⟨(Projection.kernel D I).sub_mem hy ((Projection.kernel D I).smul_mem _ hd.kernel),
      fun i hi ↦ (hf y i hi.1).trans (hz i hi)⟩,by simp [f,hjd]⟩
  have he' : f e ∈ V := hv e he.kernel fun _ hi ↦ hi.2
  have hr : R (f e) ≤ 0 := fun i ↦ neg_nonpos.mpr
    ((he.tangent _ i.property.1).trans (hf e i i.property).ge)
  have hp : 0 < (-Q) (f e) := by simp [f,hq,hn]
  obtain ⟨w,hw,hwq,hw',⟨l,hl⟩,hline⟩ := descending hinj ⟨_,he',hp,hr⟩
  refine ⟨w,hw.1.1,neg_pos.mp hwq,?_,⟨l.val,l.property.1,l.property.2,neg_injective hl⟩,
    fun i hi hi' ↦ ⟨neg_nonpos.mp (hw' ⟨i,hi,hi'⟩),fun he ↦ hw.1.2 i ⟨⟨hi,hi'⟩,he⟩⟩⟩
  intro y hy hz
  obtain ⟨b,hb⟩ := hline (f y)
    (hv _ hy fun i hi ↦ hz _ hi.1.1 hi.1.2 (hw.1.2 i hi)) (by
      intro i hi hw
      exact hi (neg_eq_zero.mpr ((hf y _ i.property).trans
        (hz _ i.property.1 i.property.2 (neg_eq_zero.mp hw)))))
  exact ⟨position D j y,b,by rw [← hb];unfold f;abel⟩

theorem Turn.neighbor (hd : Turn D I x d) (he : Turn D I x e)
    (hq : Q d = 0) (hn : Q e < 0) :
    ∃ v, Neighbor D I x d v ∧ Q v < 0 ∧ Moves D x (d+e) v := by
  obtain ⟨w,hw,hwn,hplane,⟨l,hl,hl',hl''⟩,hw'⟩ := hd.project he hq hn
  let S := univ.filter fun i ↦ position D i x = 0 ∧ 0 < position D i d
  obtain ⟨j,hj,hj'⟩ := hd.active
  have hjS : j ∈ S := mem_filter.mpr ⟨mem_univ _,hj,by rw [hj'];norm_num⟩
  obtain ⟨i,hi,hmin⟩ := exists_min_image S (fun i ↦ position D i w / position D i d) ⟨_,hjS⟩
  obtain ⟨hix,hid⟩ := (mem_filter.mp hi).2
  let a := position D i w / position D i d
  let v := w - a • d
  have hz (b) (hb : position D b d = 0) : position D b v = position D b w := by
    simp [v,hb]
  have hiv : position D i v = 0 := by
    simp [v,a,div_mul_cancel₀ _ hid.ne']
  have hv (b : ι) (hb : position D b x = 0) : 0 ≤ position D b v := by
    rcases (hd.tangent _ hb).eq_or_lt with h0|hpos
    · rw [hz b h0.symm]
      exact (hw' _ hb h0.symm).1
    unfold v
    rw [map_sub,map_smul,smul_eq_mul,sub_nonneg]
    exact (le_div_iff₀ hpos).mp (hmin b (mem_filter.mpr ⟨mem_univ _,hb,hpos⟩))
  have hplane' : Along D I x d v := by
    intro y hy hy'
    obtain ⟨s,t,rfl⟩ := hplane y hy fun b bx bd bw ↦ hy' b bx bd ((hz _ bd).trans bw)
    refine ⟨s+t*a,t,?_⟩
    unfold v
    rw [add_smul,mul_smul,smul_sub]
    abel
  have hlv := (hz _ hl').trans hl''
  have ht : Turn D I x v := by
    refine ⟨(Projection.kernel D I).sub_mem hw ((Projection.kernel D I).smul_mem a hd.kernel),
      hv,⟨l,hl,hlv⟩,?_⟩
    intro y hy hy'
    obtain ⟨s,t,rfl⟩ := hplane' y hy fun b bx _ bv ↦ hy' _ bx bv
    have hzero := hy' _ hix hiv
    rw [map_add,map_smul,map_smul,hiv,smul_zero,add_zero,smul_eq_mul] at hzero
    exact ⟨t,by rw [(mul_eq_zero.mp hzero).resolve_right hid.ne',zero_smul,zero_add]⟩
  refine ⟨v,⟨hd,ht,hplane',⟨i,hix,hid,hiv⟩,⟨l,hl,hl',hlv⟩⟩,by simp [v,hq,hwn],
    fun b hb ↦ ⟨hv b hb,fun heq ↦ ?_⟩⟩
  rw [map_add] at heq
  have he₁ := hd.tangent _ hb
  have he₂ := he.tangent _ hb
  have hb' : position D b d = 0 := by linarith
  exact (hz _ hb').trans ((hw' _ hb hb').2 (by linarith))

end GroupOptimization.TrimodularIP.Linkage
