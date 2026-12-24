import TrimodularIP.Sites.GlobalMinimum

/-! # A bounded family of tests detecting every forbidden point

At a negative initial unit lift all signed physical slacks are integers
between −1 and 2. For each possible tuple at the new sites we can
therefore use one projected inequality. Feasibility of such a tuple
would already force a target in the slab by TU rounding of its fiber.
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

variable {ι' κ' : Type} [Fintype ι'] [Fintype κ']
  {D' : Matrix ι' (Fin n) ℤ} {F' : Matrix κ' (Fin n) ℝ}
  {γ' : Fin n → ℤ} {I' : Finset ι'} {μ : Fin n → ℝ}

def tuple (I : Finset ι) (a : I → Fin 4) (i : ι) :=
  if hi : i ∈ I then ((a ⟨i,hi⟩).val:ℝ)-1 else 0

omit [Fintype ι] in
theorem tuple_bound (I : Finset ι) (a : I → Fin 4) (i : ι) : |tuple I a i| ≤ 2 := by
  unfold tuple
  split
  · rename_i hi
    have hb : ((a ⟨i,hi⟩).val:ℝ) ≤ 3 := by
      exact_mod_cast (show (a ⟨i,hi⟩).val ≤ 3 by omega)
    exact abs_le.mpr ⟨by linarith [Nat.cast_nonneg (α := ℝ) (a ⟨i,hi⟩).val],by linarith⟩
  norm_num

omit [Fintype ι] in
theorem tuple_exists (I : Finset ι) {r : Fin n → ℤ}
    (hb : ∀ i ∈ I, -1 ≤ (D *ᵥ r) i ∧ (D *ᵥ r) i ≤ 2) :
    ∃ a : I → Fin 4, Over D I (realVec r) (tuple I a) := by
  let a : I → Fin 4 := fun i ↦ ⟨((D *ᵥ r) i.val + 1).toNat,by have := hb _ i.property;omega⟩
  refine ⟨a,fun i hi ↦ ?_⟩
  rw [← realVec_mulVec,realVec_apply,tuple,dite_eq_left hi]
  change ((D *ᵥ r) i:ℝ) = (((D *ᵥ r) i + 1).toNat:ℝ) - 1
  exact_mod_cast (show (D *ᵥ r) i = (((D *ᵥ r) i + 1).toNat:ℤ) - 1 by have := hb _ hi;omega)

theorem normal_estimate (h : LocalData D F γ I) (hq : Cancellation D F I q)
    (hu : ∀ i, |u i| ≤ 2) : |normal h q ⬝ᵥ u| ≤ 2 * (I.card:ℝ) := by
  unfold dotProduct
  rw [← sum_subset (subset_univ I) (fun i _ hi ↦ by simp [normal,hi])]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have he : 2 * (I.card:ℝ) = ∑ _i ∈ I, (2:ℝ) := by simp [mul_comm]
  rw [he]
  refine sum_le_sum fun i _ ↦ ?_
  rw [abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) (normal_bound h hq i)).trans (hu _)


theorem tuple_test (h : LocalData D F γ I) (hex : Excludes D F γ)
    (hx : InQ3 D F x) (a : I → Fin 4) :
    ∃ q : Index ι κ → ℤ, 0 ≤ q ∧ slack D F q x ≤ 4 * (I.card:ℝ) ∧
      ∀ r, TargetResidue γ r → Over D I (realVec r) (tuple I a) →
        slack D F q (realVec r) < 0 := by
  by_cases hf : Feasible D F I (tuple I a)
  · refine ⟨0,le_rfl,by simp [slack,beta,reading],fun r hr he ↦ ?_⟩
    obtain ⟨y,hy,ho⟩ := hf
    obtain ⟨w,hw,ht,_⟩ := target_fiber h hr ⟨y,hy,fun i hi ↦ (ho _ hi).trans (he _ hi).symm⟩
    exact (hex w hw ht).elim
  rw [feasible_iff h] at hf
  push Not at hf
  obtain ⟨q,hq,hb⟩ := hf
  refine ⟨q,hq.2,?_,fun r hr he ↦ ?_⟩
  · have hl := (abs_le.mp (normal_estimate h hq (u := realMat D *ᵥ x)
      (fun i ↦ abs_le.mpr ⟨by linarith [hx.1 i],by linarith [hx.1 i]⟩))).1
    have hu := (abs_le.mp (normal_estimate h hq (tuple_bound I a))).2
    rw [slack,← normal_read h hq]
    linarith
  rw [slack,← normal_read h hq,over_dot h he]
  exact sub_neg.mpr hb

theorem family_tests (h : LocalData D F γ I) (hex : Excludes D F γ) (hx : InQ3 D F x) :
    ∃ Q : (I → Fin 4) → Index ι κ → ℤ,
      (∀ a, 0 ≤ Q a ∧ slack D F (Q a) x ≤ 4 * (I.card:ℝ)) ∧
      ∀ r, TargetResidue γ r → (∀ i ∈ I, -1 ≤ (D *ᵥ r) i ∧ (D *ᵥ r) i ≤ 2) →
        ∃ a, slack D F (Q a) (realVec r) < 0 := by
  choose Q hQ using tuple_test h hex hx
  refine ⟨Q,fun a ↦ ⟨(hQ a).1,(hQ a).2.1⟩,fun r hr hb ↦ ?_⟩
  obtain ⟨a,ha⟩ := tuple_exists I hb
  exact ⟨a,(hQ a).2.2 _ hr ha⟩


end Projection
end GroupOptimization.TrimodularIP.Sites
