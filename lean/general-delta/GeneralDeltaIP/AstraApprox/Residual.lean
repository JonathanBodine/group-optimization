import GeneralDeltaIP.AstraApprox.Pieces

/-! # Reading the differences from a silent circuit on one additional column -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Astra.Approx

open Matrix Polyhedra IP GroupConstrainedIP GroupSFM GroupSFM.Machine
open scoped Classical

open PortSign PortMinor Binary Function Module
open Paper.S4

variable {E : Type} [Fintype E] {K R : Submodule ℚ (E → ℚ)}
  {v x y z d : E → ℚ} {f g : Form E} {m : ℕ} {T : Matrix (Fin m) E ℤ} {a b : E → ℤ}


def Plus (x : E → ℚ) (t : ℚ) := Sum.elim x (fun _ : Unit ↦ t)

def Frames (K R : Submodule ℚ (E → ℚ)) :=
  ∀ x, atom K x → x ∉ R → ∀ i, x i ≠ 0 →
    ∃ t : ℚ, |t| = |x i| ∧ ∃ A : Submodule ℚ (E ⊕ Unit → ℚ),
      uniform A ∧ Plus x t ∈ A ∧ ∀ y, Plus y 0 ∈ A ↔ y ∈ R

theorem residual {A : Submodule ℚ (E ⊕ Unit → ℚ)} {t : ℚ} (ht : t ≠ 0)
    (frame : ∀ y, Plus y 0 ∈ A ↔ y ∈ R) (hv : atom R v) (zA : Plus z t ∈ A)
    (sz : support z ⊆ support v) {i} (vi : v i ≠ 0) (zi : z i = 0) :
    atom A (Plus z t) := by
  refine ⟨zA,fun e ↦ ht (congrFun e (.inr ())),?_⟩
  intro y hy sub
  let c := y (.inr ()) / t
  let w := y ∘ Sum.inl - c • z
  have e : Plus w 0 = y - c • Plus z t := by
    ext j
    match j with
    | .inl _ => rfl
    | .inr () => exact (sub_eq_zero.mpr (div_mul_cancel₀ _ ht).symm).symm
  have h := (frame w).mp (e.symm ▸ A.sub_mem hy (A.smul_mem c zA))
  have sw : support w ⊆ support z :=
    DetectionProof.supp (x := z) (y := y ∘ Sum.inl) Set.Subset.rfl (fun j hj ↦ sub (show Sum.inl j ∈ support y from hj)) _
  obtain ⟨u,hu⟩ := hv.2.2 _ h (sw.trans sz)
  have z₁ : w i = 0 := by_contra fun hi ↦ sw hi zi
  have uz : u = 0 := (mul_eq_zero.mp ((congrFun hu i).symm.trans z₁)).resolve_right vi
  refine ⟨c,sub_eq_zero.mp ?_⟩
  rw [← e,hu,uz,zero_smul]
  ext j; cases j <;> rfl

theorem make_pieces (uk : uniform K) (ur : uniform R) (lift : Frames K R)
    (hv : atom R v) : Pieces K v := by
  intro y hy sub
  by_cases r : y ∈ R
  · obtain ⟨a,e⟩ := hv.2.2 _ r sub
    have ne : a ≠ 0 := by rintro rfl; exact hy.2.1 (by simpa using e)
    refine ⟨v,⟨?_,fun _ _ ↦ rfl⟩,?_⟩
    · have := hy.scale (inv_ne_zero ne)
      rwa [e,inv_smul_smul₀ ne] at this
    exact Set.Subset.antisymm (by rw [e]; exact fun _ h ↦ mul_ne_zero ne h) sub
  obtain ⟨i,iy⟩ := Function.ne_iff.mp hy.2.1
  change y i ≠ 0 at iy
  have vi : v i ≠ 0 := sub iy
  let c := v i / y i
  have nc : c ≠ 0 := div_ne_zero vi iy
  let x := c • y
  have hx : atom K x := hy.scale nc
  have sx : support x = support y := by ext; simp [x,nc]
  have xi : x i = v i := div_mul_cancel₀ _ iy
  obtain ⟨t,ht,A,u,m,e⟩ := lift x hx (fun a ↦ r ((R.smul_mem_iff nc).mp a)) i (xi ▸ vi)
  have nt : t ≠ 0 := abs_ne_zero.mp (ht.symm ▸ abs_ne_zero.mpr (xi ▸ vi))
  have eq : Plus (x-v) t = Plus x t - Plus v 0 := by
    ext j
    cases j
    · rfl
    simp [Plus]
  have ax := residual nt e hv (eq.symm ▸ A.sub_mem m ((e v).mpr hv.1))
    (show support (x-v) ⊆ support v by
      simpa using DetectionProof.supp Set.Subset.rfl (sx.subset.trans sub) (1 : ℚ))
    vi (sub_eq_zero.mpr xi)
  refine ⟨x,⟨hx,fun j hj ↦ ?_⟩,sx⟩
  have vj : v j ≠ 0 := sub (sx.subset hj)
  have e₁ := uk x hx j i hj (xi ▸ vi)
  have e₂ := ur v hv j i vj vi
  by_contra bad
  have e₃ : |x j - v j| = |t| :=
    u _ ax (.inl j) (.inr ()) (sub_ne_zero.mpr bad) nt
  rw [xi] at e₁ ht
  rw [ht] at e₃
  have e₄ := abs_pos.mpr vi
  grind [abs_eq_max_neg]

end GroupOptimization.GeneralDeltaIP.Astra.Approx
