import TrimodularIP.Sites.FaceDual

/-! # Constructing an integral cancellation from a free form -/

set_option autoImplicit false
noncomputable section

namespace GroupOptimization.TrimodularIP.Sites

open Circuits Representatives Matrix Finset Function
open scoped Classical

variable {ι : Type} [Fintype ι] {V : Submodule ℝ (ι → ℝ)}

namespace Projection

variable {κ : Type} {n : ℕ} {D : Matrix ι (Fin n) ℤ}
  {F : Matrix κ (Fin n) ℝ} {γ f H Y : Fin n → ℤ} {I J : Finset ι}
  {M η : ℝ}

variable {S T : Finset ι} {i j : ι} {r : Fin n → ℤ} {x y : Fin n → ℝ}

variable [Fintype κ] {q t : Index ι κ → ℤ} {P : Form n}

def Realizes (D : Matrix ι (Fin n) ℤ) (F : Matrix κ (Fin n) ℝ)
    (P : Form n) (b : ℝ) : Prop :=
  ∃ q, 0 ≤ q ∧ beta q = b ∧ ∀ x, reading D F q x = P x

theorem center_realized (D : Matrix ι (Fin n) ℤ) (F : Matrix κ (Fin n) ℝ) (j : κ) :
    Realizes D F (centered F j) (1/3) :=
  ⟨atom (.inr j,false),atom_nn _,atom_beta _,fun x ↦ by rw [atom_read];exact eval D F x _⟩

theorem unit_realized (hp : UnitForm D F P) : Realizes D F P 1 := by
  rcases hp with ⟨i,rfl⟩|⟨j,k,rfl⟩|⟨j,k,l,rfl⟩
  · exact ⟨atom (.inl i,true),atom_nn _,atom_beta _,fun x ↦ by rw [atom_read]; rfl⟩
  · obtain ⟨t,ht,bt,et⟩ := center_realized D F j
    refine ⟨t + atom (.inr k,true),add_nonneg ht (atom_nn _),?_,fun x ↦ ?_⟩
    · rw [beta_add,bt,atom_beta];norm_num [rhs]
    rw [read_add,et,atom_read,LinearMap.sub_apply,show centered F k = -row (F k) by rfl,LinearMap.neg_apply,sub_neg_eq_add]
    rfl
  obtain ⟨u,hu,bu,eu⟩ := center_realized D F j
  obtain ⟨v,hv,bv,ev⟩ := center_realized D F k
  obtain ⟨w,hw,bw,ew⟩ := center_realized D F l
  exact ⟨u+v+w,add_nonneg (add_nonneg hu hv) hw,by rw [beta_add,beta_add,bu,bv,bw];norm_num,
    fun x ↦ by rw [read_add,read_add,eu,ev,ew];rfl⟩

omit [Fintype κ] in
theorem center_residue (h : LocalData D F γ I) (j : κ) (r : Fin n → ℤ) :
    ∃ z : ℤ, centered F j (realVec r) =
      (2/3:ℝ) * (∑ i ∈ I, ((D *ᵥ r) i : ℝ)) + z := by
  obtain ⟨t,ht⟩ := residue_eval h.rows.rounding r j
  obtain ⟨u,hu⟩ := h.character r
  have he := congrArg (Int.cast (R := ℝ)) hu
  push_cast at he
  refine ⟨u - t - ∑ i ∈ I, (D *ᵥ r) i,?_⟩
  change -(F *ᵥ realVec r) j = _
  push_cast
  linarith

omit [Fintype κ] in
theorem unit_integral (h : LocalData D F γ I) (hp : UnitForm D F P) (r : Fin n → ℤ) :
    ∃ z : ℤ, P (realVec r) = (z:ℝ) := by
  rcases hp with ⟨i,rfl⟩|⟨j,k,rfl⟩|⟨j,k,l,rfl⟩
  · exact ⟨(D *ᵥ r) i,congrFun (realVec_mulVec D r).symm i⟩
  · obtain ⟨u,hu⟩ := center_residue h j r
    obtain ⟨v,hv⟩ := center_residue h k r
    exact ⟨u-v,by rw [LinearMap.sub_apply,hu,hv];push_cast;ring⟩
  obtain ⟨u,hu⟩ := center_residue h j r
  obtain ⟨v,hv⟩ := center_residue h k r
  obtain ⟨w,hw⟩ := center_residue h l r
  refine ⟨2 * (∑ i ∈ I, (D *ᵥ r) i) + u+v+w,?_⟩
  rw [LinearMap.add_apply,LinearMap.add_apply,hu,hv,hw]
  push_cast
  ring

theorem realize_on (h : LocalData D F γ I) (hs : S ⊆ I) (hm : NoMulti D I S)
    {b : ℝ} (hp : Realizes D F P b) (hf : Free D I P) (a : ι → ℝ)
    (hl : ∀ i ∈ S, Lower D I P i (a i))
    (hi : ∀ r : Fin n → ℤ, footprint D I r ⊆ S →
      ∃ z : ℤ, P (realVec r) - charge D S a (realVec r) = (z : ℝ)) :
    ∃ q, 0 ≤ q ∧ beta q = b ∧ realVec q ∈ orth (freeSpace D F I) ∧
      ∀ i : I, i.val ∈ S → coeff h q i = a i := by
  have hn (r) (hr : PositionRay D r) (he : footprint D I r ⊆ S) :
      0 ≤ (P - charge D S a) (realVec r) := by
    rw [LinearMap.sub_apply,sub_nonneg,charge_ray h hs hr he]
    rcases classify_ray hm hr he with hz|⟨i,hi,hz⟩
    · rw [hz,sum_empty]
      exact hf _ ((ray_fiber h hr (empty_subset _)).mpr hz)
    rw [hz,sum_singleton]
    exact hl i hi _ (lift_mem h ⟨hr,hz⟩)
  obtain ⟨u,hu,he⟩ := dual_face h (P := P - charge D S a) hi hn
  obtain ⟨q,hq,hb,hx⟩ := hp
  have eq (x) (hx' : x ∈ kernel D (I \ S)) :
      reading D F (q + low κ u) x = charge D S a x := by
    rw [read_add,low_read,hx,he _ hx',LinearMap.sub_apply]
    ring
  refine ⟨_,add_nonneg hq (low_nn κ hu),by rw [beta_add,low_beta,hb,add_zero],?_,?_⟩
  · rintro _ ⟨x,hk,rfl⟩
    change reading D F (q + low κ u) x = 0
    rw [eq x (mem_kernel.mpr fun i hi ↦ mem_kernel.mp hk i (mem_sdiff.mp hi).1),charge_eval]
    exact sum_eq_zero fun i hi ↦ by rw [mem_kernel.mp hk i (hs hi),mul_zero]
  intro i hi
  have hk : realVec (lift h i) ∈ kernel D (I \ S) := by
    apply mem_kernel.mpr
    intro j hj
    obtain ⟨hj,hj'⟩ := mem_sdiff.mp hj
    rw [(unit_eval h i).2 j hj,ite_eq_right (show j ≠ i.val from fun e ↦ hj' (e ▸ hi))]
  rw [coeff,eq _ hk,charge_eval]
  rw [sum_congr rfl (fun j hj ↦ congrArg (a j * ·) ((unit_eval h i).2 j (hs hj)))]
  simp [hi]

end Projection
end GroupOptimization.TrimodularIP.Sites
