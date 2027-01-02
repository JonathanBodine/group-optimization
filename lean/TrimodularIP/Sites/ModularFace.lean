import TrimodularIP.Sites.PhysicalPrice
import TrimodularIP.Algorithm.FaceIntegral
import TrimodularIP.Algorithm.BoxLP

/-! # No compatible face for a modular dependency in the physical box -/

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

variable {S U : Finset ι} {i j : ι} {r : Fin n → ℤ} {x y : Fin n → ℝ}

variable [Fintype κ] {q t : Index ι κ → ℤ} {P : Form n}

open GroupOptimization.TrimodularIP.Positive

variable {v d : Fin n → ℝ} {p l : ι} {a : ι ⊕ κ} {z : ι ⊕ κ → ℤ}

variable {h : LocalData D F γ I} {u w : ι → ℝ}

variable {ι' κ' : Type} [Fintype ι'] [Fintype κ']
  {D' : Matrix ι' (Fin n) ℤ} {F' : Matrix κ' (Fin n) ℝ}
  {γ' : Fin n → ℤ} {I' : Finset ι'} {μ : Fin n → ℝ}

namespace Modular

variable {X : UnitBox (ι ⊕ κ) n} {B : Matrix (Fin n) (Fin n) ℤ}
    {K : Finset (ι ⊕ κ)} {b : ι ⊕ κ → ℤ} {m : ℤ} {o : Fin n → ℤ}

omit [Fintype ι] [Fintype κ] in
theorem full (g : Physical D F γ X B o) (hm : MassRows D F γ) : Full X.Q := by
  apply mulVec_injective_iff.mp
  intro y z he
  rw [g.slopes,← mulVec_mulVec,← mulVec_mulVec] at he
  apply mulVec_injective_of_det_ne_zero g.unit.ne_zero
  apply hm.rounding.injective
  exact funext fun i ↦ congrFun he (.inl i)

omit [Fintype ι] [Fintype κ] in
theorem physical_preimage (g : Physical D F γ X B o) (hm : MassRows D F γ)
    (ht : TargetResidue γ r) :
    ∃ w : Fin n → ℤ, realVec o + realMat B *ᵥ realVec w = realVec r := by
  have hd : (3:ℤ) ∣ γ ⬝ᵥ (r - o) := by
    have ho := g.origin
    unfold TargetResidue at ho ht
    rw [dotProduct_sub]
    omega
  obtain ⟨w,hw⟩ := (PrimeBasis.lattice (Or.inr rfl)
    (show |B.det| = 3 by rw [g.det];norm_num) hm.nonzero g.kills _).mpr hd
  exact ⟨w,by rw [← realVec_mulVec,hw,← realVecAdd,add_sub_cancel]⟩

theorem no_face (g : Physical D F γ X B o) (hm : MassRows D F γ)
    (hex : Excludes D F γ) (hp : m = 2 ∨ m = 3)
    (hi : LinearIndepOn ℝ (realMat X.Q).row (K : Set (ι ⊕ κ)))
    (hd : X.Dependence K m z) (hb : UnitBox.Pattern K b)
    (ht : TargetResidue γ r) (he : ∀ i ∈ K, Positive.read D F (realVec r) i = b i) :
    ∀ x, ¬X.Face K b x := by
  obtain ⟨w,hw⟩ := physical_preimage g hm ht
  have hc : X.Compatible K m z b := by
    refine ⟨by simp [g.free],?_⟩
    have eq : z ⬝ᵥ (b - X.a) = z ⬝ᵥ (X.Q *ᵥ w) := by
      refine sum_congr rfl fun i _ ↦ ?_
      by_cases hk : i ∈ K
      · congr 1
        apply Int.cast_injective (α := ℝ)
        rw [Pi.sub_apply,Int.cast_sub,← he i hk,← hw,← g.slack,UnitBox.slack,
          ← realVec_mulVec,realVec_apply,add_sub_cancel_left]
      simp [hd.supported i hk]
    rw [eq]
    exact hd.kills _
  obtain ⟨_|x,hx⟩ := UnitBox.face_answer_exists (full g hm) 0 hb
  · exact hx
  have hv := UnitBox.compatible_vertex (X := X) (fun f ↦ ?_) hp hi hd hb hc hx.1 hx.2.1
  · obtain ⟨u,hu,ht'⟩ := g.target (x := x) rfl hv
    exact fun _ _ ↦ hex u (hu.symm ▸ (g.feasible x).mp hx.1.1) ht'
  · have he := g.minor hm f
    change |(realMat (X.Q.submatrix f id)).det| ≤ 3 at he
    rw [realMat_det] at he
    exact_mod_cast he

end Modular

end Projection
end GroupOptimization.TrimodularIP.Sites
