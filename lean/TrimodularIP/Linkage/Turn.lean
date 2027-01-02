import TrimodularIP.Linkage.Corner

/-! # Extreme directions on an exposed fiber face -/

set_option autoImplicit false
noncomputable section

namespace GroupOptimization.TrimodularIP.Linkage

open Circuits Representatives Sites Sites.Projection Matrix Finset Function
open scoped Classical

variable {ι κ τ : Type} [Fintype ι] {n : ℕ} {D : Matrix ι (Fin n) ℤ}
  {F : Matrix κ (Fin n) ℝ} {γ r : Fin n → ℤ} {I J S T : Finset ι}
  {x y z d : Fin n → ℝ} {i j a b : ι} {P c : Form n}

variable {v e : Fin n → ℝ}

structure Turn (D : Matrix ι (Fin n) ℤ) (I : Finset ι) (x d : Fin n → ℝ) : Prop where
  kernel : d ∈ Projection.kernel D I
  tangent : ∀ j, position D j x = 0 → 0 ≤ position D j d
  active : ∃ j, position D j x = 0 ∧ position D j d = 1
  line : ∀ y ∈ Projection.kernel D I,
    (∀ j, position D j x = 0 → position D j d = 0 → position D j y = 0) →
      ∃ t : ℝ, y = t • d

theorem Corner.turn (h : Corner D I x) (he : e ∈ kernel D I)
    (hn : ∀ j, position D j x = 0 → 0 ≤ position D j e)
    (hp : P e < 0) :
    ∃ d, Turn D I x d ∧ Moves D x e d ∧ P d < 0 := by
  let Z := {j | position D j x = 0}
  let A := {j | position D j x = 0 ∧ position D j e = 0}
  let V := kernel D I ⊓ vanishing D A
  let R : (Fin n → ℝ) →ₗ[ℝ] (Z → ℝ) := LinearMap.pi fun j ↦ -position D j.val
  have hinj : ∀ z ∈ V, R z = 0 → z = 0 :=
    fun z hz hr ↦ h z hz.1 fun j hj ↦ neg_eq_zero.mp (congrFun hr (⟨j,hj⟩ : Z))
  have hm : e ∈ V := ⟨he,fun _ hj ↦ hj.2⟩
  have hf : R e ≤ 0 := fun j ↦ neg_nonpos.mpr (hn j.val j.property)
  obtain ⟨d,hd,hpd,hr,⟨j,hj⟩,hl⟩ := descending hinj ⟨e,hm,
    (show 0 < (-P) e from neg_pos.mpr hp),hf⟩
  have mov : Moves D x e d := fun k hk ↦
    ⟨neg_nonpos.mp (hr ⟨k,hk⟩),fun he ↦ hd.2 k ⟨hk,he⟩⟩
  refine ⟨d,⟨hd.1,fun j hj ↦ (mov j hj).1,⟨j.val,j.property,neg_injective hj⟩,?_⟩,mov,neg_pos.mp hpd⟩
  intro y hy hz
  refine hl y ⟨hy,fun k hk ↦ hz k hk.1 (hd.2 k hk)⟩ fun k hk hd' ↦ hk ?_
  change -position D k.val d = 0 at hd'
  exact neg_eq_zero.mpr (hz k.val k.property (neg_eq_zero.mp hd'))

theorem Moves.flat (h : Moves D x e d) (ho : Optimal D I c x) (hx : 0 ≤ realMat D *ᵥ x)
    (hd : d ∈ Projection.kernel D I) (he : e ∈ Projection.kernel D I)
    (hn : ∀ j, position D j x = 0 → 0 ≤ position D j e) (hz : c e = 0) :
    c d = 0 := by
  obtain ⟨t,ht,hs⟩ := short (Set.toFinite {j | position D j x = 0})
    (fun j ↦ position D j e) (fun j ↦ position D j d) hn
    (fun j hj he ↦ ((h j hj).2 he).le)
  have hc := ho.tangent hx hd (fun i hi ↦ (h i hi).1)
  have hc' := ho.tangent hx ((Projection.kernel D I).sub_mem he ((Projection.kernel D I).smul_mem t hd))
    fun i hi ↦ by rw [map_sub,map_smul,sub_nonneg];exact hs i hi
  rw [map_sub,map_smul,smul_eq_mul,hz,zero_sub,neg_nonneg] at hc'
  exact le_antisymm (nonpos_of_mul_nonpos_right hc' ht) hc

theorem Turn.incident (h : Turn D I z d) (hm : LocalData D F γ I)
    (hi : i ∈ I) (hx : x ∈ Lifts D I i) (hb : Below D x z) :
    Incident D i x d := by
  refine ⟨pivot_lift hm hi hx,mem_kernel.mp h.kernel i hi,fun w hw hz ↦ ?_⟩
  obtain ⟨r,hr,rfl⟩ := hx
  apply h.line w _ (fun k hk ↦ hz k (hb k hk))
  refine mem_kernel.mpr fun j hj ↦ ?_
  by_cases he : j = i
  · subst j;exact hw
  exact hz j (by rw [position_apply,(lift_mem hm hr).2 j hj];simp [bit,he])
    (mem_kernel.mp h.kernel j hj)

theorem Turn.joint (h : Turn D I z d) (hm : LocalData D F γ I)
    (hi : i ∈ I) (hx : x ∈ Lifts D I i) (hb : Below D x z) :
    Joint D (attachDir d (fun _ : Unit ↦ x)) := by
  obtain ⟨j,hj,hd⟩ := h.active
  have inc := h.incident hm hi hx hb
  have edge : Edge D (fun _ : Unit ↦ i) (fun _ ↦ x) d :=
    ⟨fun _ _ ↦ by simp [inc.pivot.1],fun _ ↦ inc.kernel,
      fun w hw hz ↦ inc.line w (hw ()) fun k hk ↦ hz k (fun _ ↦ hk)⟩
  exact edge.append j (.inl rfl) hd (fun _ ↦ hb j hj) fun _ ↦ .inl rfl

theorem Turn.not_opposite (h : Turn D I z d) (hm : LocalData D F γ I)
    (hi : i ∈ I) (hx : x ∈ Lifts D I i) (hb : Below D x z)
    {j k : κ} (hj : centered F j x = 2/3) (hk : centered F k x = 2/3)
    (he : centered F j d = -1) (hf : centered F k d = 1) : False := by
  have hm' := (h.joint hm hi hx hb).minor hm.rows ![.inr j,.inr k] ![some (),none]
  have eq (k : κ) (v : Fin n → ℝ) : (stacked D F *ᵥ v) (.inr k) = -centered F k v :=
    (neg_neg _).symm
  norm_num [Matrix.det_fin_two,attachDir,eq,hj,hk,he,hf] at hm'

theorem Turn.ternary (h : Turn D I z d) (hm : LocalData D F γ I)
    (j : κ) : centered F j d = -1 ∨ centered F j d = 0 ∨ centered F j d = 1 := by
  obtain ⟨k,_,hk⟩ := h.active
  have hp : Pivot D d k := by
    refine ⟨hk,fun y hz he ↦ ?_⟩
    obtain ⟨t,rfl⟩ := h.line y (mem_kernel.mpr fun i hi ↦ hz i (mem_kernel.mp h.kernel i hi))
      (fun i _ hd ↦ hz i hd)
    simp [hk] at he
    simp [he]
  obtain ⟨m,he⟩ := (Reading.hit j).integral hm h.kernel hp
  have hb := (hp.bound hm.rows).hit j
  rw [he] at hb ⊢
  have hle : |m| ≤ 1 := by exact_mod_cast hb
  exact_mod_cast (show m = -1 ∨ m = 0 ∨ m = 1 by have := abs_le.mp hle;omega)

end GroupOptimization.TrimodularIP.Linkage
