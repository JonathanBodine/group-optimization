import TrimodularIP.Sites.Certificates

/-! # Integral duality on the face of a collection of sites

Only the free space and the selected unit fibers matter. We may therefore
fix all other site coordinates to zero before applying cone duality.
-/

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

omit [Fintype κ] in
theorem pull_form (h : LocalData D F γ I) (P : Form n) :
    ∃ a : ι → ℝ, ∀ x, a ⬝ᵥ (realMat D *ᵥ x) = P x := by
  choose i hi using h.rows.identityRows
  refine ⟨∑ j, P (Pi.single j 1) • (Pi.single (i j) 1),fun x ↦ ?_⟩
  have he : (∑ j, x j • Pi.single j (1:ℝ)) = x := by
    ext j;simp [Finset.sum_apply,Pi.single_apply]
  calc
    _ = P (∑ j, x j • Pi.single j 1) := by
      rw [sum_dotProduct,map_sum]
      apply sum_congr rfl
      intro j _
      rw [smul_dotProduct,single_dotProduct,one_mul,hi,map_smul,smul_eq_mul,smul_eq_mul,mul_comm]
    _ = _ := by rw [he]

omit [Fintype κ] in
theorem dual_face (h : LocalData D F γ I)
    (hi : ∀ r : Fin n → ℤ, footprint D I r ⊆ S → ∃ z : ℤ, P (realVec r) = (z:ℝ))
    (hn : ∀ r, PositionRay D r → footprint D I r ⊆ S → 0 ≤ P (realVec r)) :
    ∃ b : ι → ℤ, 0 ≤ b ∧ ∀ x, x ∈ kernel D (I \ S) →
      realVec b ⬝ᵥ (realMat D *ᵥ x) = P x := by
  let A := (↑(I \ S) : Set ι)ᶜ
  let W := inside (columns D) A
  have hw := unit_inside (UnitSpace.of_columns h.rows.tu) A
  obtain ⟨a,ha⟩ := pull_form h P
  have hs {r : Fin n → ℤ} (hr : realVec (D *ᵥ r) ∈ W) : footprint D I r ⊆ S := by
    intro i hi
    obtain ⟨hi,hn⟩ := mem_footprint.mp hi
    by_contra h
    exact (mem_inside.mp hr).2 (show i ∈ support (realVec (D *ᵥ r)) by simpa)
      (show i ∈ I \ S from mem_sdiff.mpr ⟨hi,h⟩)
  have hai : IntegralOn W a := by
    intro z hz
    obtain ⟨r,rfl⟩ := h.rows.rounding.lift (mem_inside.mp hz).1
    rw [realVec_mulVec,ha]
    exact hi r (hs hz)
  obtain ⟨g,_,hg,_,_⟩ := integralSignedMinimum hw hai (le_refl (0:ι → ℝ))
  have hc (z) (hz : Circuit W z) (hp : 0 ≤ z) : 0 ≤ row (realVec g) (realVec z) := by
    obtain ⟨r,rfl⟩ := h.rows.rounding.lift (mem_inside.mp hz.elementary.mem).1
    change 0 ≤ realVec g ⬝ᵥ _
    rw [hg _ hz.elementary.mem,realVec_mulVec,ha]
    exact hn r ⟨circuit_inside hz,hp⟩ (hs hz.elementary.mem)
  obtain ⟨b,hb,he⟩ := integral_nonneg_dual hw.dual
    (cone_nonneg hw.stable (row (realVec g)) hc)
  refine ⟨b,hb,fun x hx ↦ ?_⟩
  have hw' : realMat D *ᵥ x ∈ W := mem_inside.mpr ⟨⟨x,rfl⟩,ker_support.mp hx⟩
  rw [he _ hw',hg _ hw',ha]

def low (κ : Type) (b : ι → ℤ) : Index ι κ → ℤ
  | (.inl i,false) => b i
  | _ => 0

omit [Fintype ι] [Fintype κ] in
theorem low_nn (κ : Type) {b : ι → ℤ} (hb : 0 ≤ b) : 0 ≤ low κ b := by
  rintro ⟨i|j,c⟩ <;> cases c
  · exact hb i
  all_goals exact le_rfl

theorem low_beta (κ : Type) [Fintype κ] (b : ι → ℤ) : beta (low κ b) = 0 := by
  simp [beta,dotProduct,Fintype.sum_prod_type,Fintype.sum_sum_type,low,rhs]

theorem low_read (D : Matrix ι (Fin n) ℤ) (F : Matrix κ (Fin n) ℝ)
    (b : ι → ℤ) (x : Fin n → ℝ) :
    reading D F (low κ b) x = -(realVec b ⬝ᵥ (realMat D *ᵥ x)) := by
  simp [reading,dotProduct,Fintype.sum_prod_type,Fintype.sum_sum_type,low,eval,stacked,
    fromRows_mulVec,sum_neg_distrib]

def charge (D : Matrix ι (Fin n) ℤ) (S : Finset ι) (a : ι → ℝ) : Form n :=
  ∑ i ∈ S, a i • position D i

omit [Fintype ι] in
theorem charge_eval (D : Matrix ι (Fin n) ℤ) (S : Finset ι) (a : ι → ℝ) (x : Fin n → ℝ) :
    charge D S a x = ∑ i ∈ S, a i * (realMat D *ᵥ x) i := by
  simp only [charge,LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul];rfl

omit [Fintype κ] in
theorem charge_ray (h : LocalData D F γ I) (hs : S ⊆ I)
    (hr : PositionRay D r) (he : footprint D I r ⊆ S) (a : ι → ℝ) :
    charge D S a (realVec r) = ∑ i ∈ footprint D I r, a i := by
  rw [charge_eval,← sum_subset he (f := fun i ↦ a i * (realMat D *ᵥ realVec r) i)]
  · exact sum_congr rfl fun i hi ↦ by simp [reading_bit h hr (hs (he hi)),bit,hi]
  intro i hi hn
  simp [reading_bit h hr (hs hi),bit,hn]

end Projection
end GroupOptimization.TrimodularIP.Sites
