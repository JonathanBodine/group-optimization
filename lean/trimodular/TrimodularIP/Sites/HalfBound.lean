import TrimodularIP.Sites.HalfSite

/-! # Tangent estimate for six hit sets

Keep all leaves in the cone. The coefficient of every leaf is two
except on the selected linked set J, where it is only one.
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

variable {S U : Finset ι} {i j : ι} {r : Fin n → ℤ} {x y : Fin n → ℝ}

variable [Fintype κ] {q t : Index ι κ → ℤ} {P : Form n}

open GroupOptimization.TrimodularIP.Positive

variable {v d : Fin n → ℝ} {p l : ι} {a : ι ⊕ κ} {z : ι ⊕ κ → ℤ}

variable {h : LocalData D F γ I} {u w : ι → ℝ}

def sixForm (D : Matrix ι (Fin n) ℤ) (I J : Finset ι) (p : ι) : Form n :=
  (2:ℝ) • wt D (I.erase p) - (4:ℝ) • position D p - wt D J

omit [Fintype ι] in
theorem six_eval (D : Matrix ι (Fin n) ℤ) (I J : Finset ι) (p : ι) (d : Fin n → ℝ) :
    sixForm D I J p d = 2 * wt D (I.erase p) d - 4 * (realMat D *ᵥ d) p - wt D J d := by
  simp only [sixForm,LinearMap.sub_apply,LinearMap.smul_apply,smul_eq_mul]
  rfl

theorem six_integral (hc : Chart D F γ v 2) (ho : Over D I v (halfSite p))
    (hs : J ⊆ I.erase p) (hd : LatticeStep (T D F v d)) :
    ∃ k : ℤ, sixForm D I J p d = k := by
  obtain ⟨a,ha⟩ := hc.steps d hd (.inl p)
  change ((2:ℤ):ℝ) * (realMat D *ᵥ d) p = a at ha
  norm_num at ha
  obtain ⟨z,hz⟩ := hd
  have aux (S : Finset ι) (hS : S ⊆ I.erase p) :
      wt D S d = ((∑ i ∈ S, z (.inl i) : ℤ) : ℝ) := by
    rw [wt_eval,Int.cast_sum]
    refine sum_congr rfl fun i hi ↦ ?_
    obtain ⟨hne,hI⟩ := mem_erase.mp (hS hi)
    rw [← T_old (F := F) ((ho i hI).trans (half_away hne)),← hz,realVec_apply]
  refine ⟨2*(∑ i ∈ I.erase p, z (.inl i)) - 2*a - ∑ i ∈ J, z (.inl i),?_⟩
  rw [six_eval,aux _ hs,aux _ Subset.rfl,Int.cast_sub,Int.cast_sub,Int.cast_mul,Int.cast_mul]
  norm_num
  linarith

theorem hit_estimate (h : LocalData D F γ I) (hp : p ∈ I)
    (ha : Admitted h (halfSite p) u)
    (hu : ∀ i ∈ I.erase p, 0 ≤ u i)
    (hq : Cancellation D F I q) (hb : beta q = 1/3) (hg : normal h q p = 2/3) :
    0 ≤ ∑ i ∈ I.erase p, (1 + 3 * normal h q i) * u i ∧
    (∑ i ∈ I.erase p, (1 + 3 * normal h q i) * u i) ≤
      (∑ i ∈ I.erase p, u i) - 2 * u p := by
  constructor
  · refine sum_nonneg fun i hi ↦ mul_nonneg ?_ (hu i hi)
    rcases normal_hit h hq hb (mem_erase.mp hi).2 with e|e <;> linarith
  have ht := ha q hq (by rw [halfSite,dotProduct_single,hg,hb];ring)
  unfold dotProduct at ht
  rw [← sum_subset (subset_univ I) (fun i _ hi ↦ by simp [normal,hi]),
    ← add_sum_erase _ _ hp,hg] at ht
  simp only [add_mul,one_mul,mul_assoc,sum_add_distrib,← mul_sum]
  linarith

theorem six_bound (h : LocalData D F γ I) (hp : p ∈ I) (hit : Hit h {p})
    (hc : Chart D F γ v 2) (ho : Over D I v (halfSite p))
    (hs : J ⊆ I.erase p) (hl : ∀ i ∈ J, Hit h {p,i})
    (hr : TangentRay D F v d) : 0 ≤ sixForm D I J p d := by
  let u := realMat D *ᵥ d
  have hu (i) (hi : i ∈ I.erase p) : u i = 0 ∨ u i = 1 := by
    obtain ⟨hn,hI⟩ := mem_erase.mp hi
    exact hr.binary hc ((ho _ hI).trans (half_away hn))
  have hn (i) (hi : i ∈ I.erase p) : 0 ≤ u i := by
    rcases hu _ hi with e|e <;> linarith
  have ha := hr.admitted h hc ho
  rw [six_eval,wt_eval,wt_eval]
  change 0 ≤ 2 * (∑ i ∈ I.erase p, u i) - 4 * u p - ∑ i ∈ J, u i
  by_cases hz : ∀ i ∈ J, u i = 0
  · obtain ⟨_,q,hq,hb,hg⟩ := (hit_def _ _).mp hit
    obtain ⟨h₁,h₂⟩ := hit_estimate h hp ha hn hq hb (hg _ (mem_singleton_self p))
    rw [sum_eq_zero hz]
    linarith
  push Not at hz
  obtain ⟨i,hi,hi'⟩ := hz
  have h1 := (hu _ (hs hi)).resolve_left hi'
  obtain ⟨_,q,hq,hb,hg⟩ := (hit_def _ _).mp (hl _ hi)
  have he := (hit_estimate h hp ha hn hq hb (hg _ (by simp))).2
  have hf := single_le_sum (f := fun k ↦ (1+3*normal h q k)*u k)
    (fun k hk ↦ mul_nonneg (by
      rcases normal_hit h hq hb (mem_erase.mp hk).2 with e|e <;> linarith) (hn k hk)) (hs hi)
  rw [hg _ (by simp),h1] at hf
  have hs' : (∑ i ∈ J, u i) ≤ ∑ i ∈ I.erase p, u i :=
    sum_le_sum_of_subset_of_nonneg hs fun i hi _ ↦ hn _ hi
  obtain ⟨z,hz,hd,_⟩ := hr.witness
  have hp' : |u p| ≤ 3/((2:ℤ):ℝ) := hc.bound z hz d hd (.inl p)
  norm_num at hp'
  linarith [(abs_le.mp hp').2]


end Projection
end GroupOptimization.TrimodularIP.Sites
