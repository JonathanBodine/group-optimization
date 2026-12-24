import TrimodularIP.Sites.AnchorSteps

/-! # Projected normals, extended by zero off the sites -/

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

variable {h : LocalData D F γ I}

def normal (h : LocalData D F γ I) (q : Index ι κ → ℤ) (i : ι) : ℝ :=
  if hi : i ∈ I then coeff h q ⟨i,hi⟩ else 0

theorem normal_in (h : LocalData D F γ I) (q : Index ι κ → ℤ) (hi : i ∈ I) :
    normal h q i = coeff h q ⟨i,hi⟩ := dite_eq_left hi

theorem normal_eval (h : LocalData D F γ I) (q : Index ι κ → ℤ) (u : ι → ℝ) :
    normal h q ⬝ᵥ u = coeff h q ⬝ᵥ (fun i : I ↦ u i) := by
  unfold dotProduct
  rw [← sum_subset (subset_univ I) (f := fun i ↦ normal h q i * u i)
    (fun i _ hi ↦ by simp [normal,hi]),Finset.sum_subtype I (p := fun i ↦ i ∈ I) (fun _ ↦ Iff.rfl)]
  exact sum_congr rfl fun i _ ↦ by rw [normal_in h q i.property]

theorem feasible_iff (h : LocalData D F γ I) (u : ι → ℝ) :
    Feasible D F I u ↔ ∀ q, Cancellation D F I q → normal h q ⬝ᵥ u ≤ beta q := by
  simp only [normal_eval,projection h]

theorem normal_read (h : LocalData D F γ I) (hq : Cancellation D F I q)
    (x : Fin n → ℝ) : normal h q ⬝ᵥ (realMat D *ᵥ x) = reading D F q x := by
  let u := realMat D *ᵥ x
  let y := ∑ i : I, u i.val • realVec (lift h i)
  have hy (i) (hi : i ∈ I) : (realMat D *ᵥ y) i = u i := by
    unfold y
    rw [mulVec_sum,Finset.sum_apply,sum_eq_single (⟨i,hi⟩ : I)]
    · rw [mulVec_smul,Pi.smul_apply,(unit_eval h _).2 i hi];simp
    · intro j _ hn
      have hn' : i ≠ j.val := fun e ↦ hn (Subtype.ext e.symm)
      simp [mulVec_smul,(unit_eval h j).2 i hi,hn']
    simp
  rw [normal_eval,← same hq hy,reading]
  unfold y
  rw [mulVec_sum,dotProduct_sum]
  exact sum_congr rfl fun i _ ↦ by rw [mulVec_smul,dotProduct_smul,smul_eq_mul,mul_comm];rfl

theorem normal_bound (h : LocalData D F γ I) (hq : Cancellation D F I q) (i : ι) :
    |normal h q i| ≤ 1 := by
  by_cases hi : i ∈ I
  · rw [normal_in _ _ hi];exact coeff_abs h hq _
  simp [normal,hi]

theorem normal_hit (h : LocalData D F γ I) (hq : Cancellation D F I q) (hb : beta q = 1/3)
    (hi : i ∈ I) : normal h q i = 2/3 ∨ normal h q i = -1/3 := by
  rw [normal_in _ _ hi]; exact hit_values h hq hb _

theorem normal_cover (h : LocalData D F γ I) (hq : Cancellation D F I q) (hb : beta q = 1)
    (hi : i ∈ I) : normal h q i = 1 ∨ normal h q i = 0 ∨ normal h q i = -1 := by
  rw [normal_in _ _ hi]; exact cover_values h hq hb _

theorem normal_zero (h : LocalData D F γ I) (hq : Cancellation D F I q) (hb : beta q = 0)
    (i : ι) : normal h q i ≤ 0 := by
  by_cases hi : i ∈ I
  · rw [normal_in _ _ hi];exact zero_coeff h hq hb _
  simp [normal,hi]

theorem hit_def (h : LocalData D F γ I) (S : Finset ι) :
    Hit h S ↔ S ⊆ I ∧ ∃ q, Cancellation D F I q ∧ beta q = 1/3 ∧ ∀ i ∈ S, normal h q i = 2/3 := by
  constructor
  · rintro ⟨hs,q,hq,hb,he⟩
    exact ⟨hs,q,hq,hb,fun i hi ↦ (normal_in h q (hs hi)).trans (he _ hi)⟩
  rintro ⟨hs,q,hq,hb,he⟩
  exact ⟨hs,q,hq,hb,fun i hi ↦ (normal_in h q i.property).symm.trans (he _ hi)⟩

theorem covered_def (h : LocalData D F γ I) (S : Finset ι) :
    Covered h S ↔ S ⊆ I ∧ ∃ q, Cancellation D F I q ∧ beta q = 1 ∧ ∀ i ∈ S, normal h q i = 1 := by
  constructor
  · rintro ⟨hs,q,hq,hb,he⟩
    exact ⟨hs,q,hq,hb,fun i hi ↦ (normal_in h q (hs hi)).trans (he _ hi)⟩
  rintro ⟨hs,q,hq,hb,he⟩
  exact ⟨hs,q,hq,hb,fun i hi ↦ (normal_in h q i.property).symm.trans (he _ hi)⟩

theorem Hit.mono (ha : Hit h S) (hs : U ⊆ S) : Hit h U := by
  obtain ⟨hi,q,hq,hb,he⟩ := ha
  exact ⟨hs.trans hi,q,hq,hb,fun i hi ↦ he _ (hs hi)⟩

theorem Covered.mono (ha : Covered h S) (hs : U ⊆ S) : Covered h U := by
  obtain ⟨hi,q,hq,hb,he⟩ := ha
  exact ⟨hs.trans hi,q,hq,hb,fun i hi ↦ he _ (hs hi)⟩

end Projection
end GroupOptimization.TrimodularIP.Sites
