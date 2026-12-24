import TrimodularIP.Sites.ModularCircuit

/-! # Bounding the cost of a separator by three times the dependency size -/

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

def outside (K : Finset (ι ⊕ κ)) (q : Index ι κ → ℤ) (a : Index ι κ) :=
  if a.1 ∈ K then 0 else q a

def diff (q : Index ι κ → ℤ) (i : ι ⊕ κ) : ℝ := realVec q (i,true) - realVec q (i,false)

theorem aux_cost (g : Physical D F γ X B o)
    (hs : ∀ x, realVec q ⬝ᵥ (side X K b - realMat (both X) *ᵥ x) < 0)
    (y : Fin n → ℝ) :
    slack D F (outside K q) y <
      ∑ i ∈ K, diff q i * (Positive.read D F y i - b i) := by
  let x := (realMat B)⁻¹ *ᵥ (y - realVec o)
  have hx : realVec o + realMat B *ᵥ x = y := by
    unfold x
    rw [mulVec_mulVec,mul_nonsing_inv _ g.unit,one_mulVec]
    abel
  have he (i) : Positive.read D F y i = (X.a i:ℝ) + (realMat X.Q *ᵥ x) i := by
    rw [← hx,← g.slack,UnitBox.slack]
  apply sub_neg.mp
  refine lt_of_eq_of_lt ?_ (hs x)

  have hf : univ.filter (fun i ↦ i ∈ K) = K := by ext; simp
  rw [slack_sum,Fintype.sum_prod_type,← hf,sum_filter,dotProduct,Fintype.sum_prod_type,
      ← sum_sub_distrib]
  refine sum_congr rfl fun i _ ↦ ?_
  by_cases hi : i ∈ K <;>
    simp [slack_atom,he,side,eval_both,diff,outside,hi] <;> ring_nf; simp

theorem bit_test (g : Physical D F γ X B o) (hm : MassRows D F γ)
    (hex : Excludes D F γ) (hp : m = 2 ∨ m = 3)
    (hi : LinearIndepOn ℝ (realMat X.Q).row (K : Set (ι ⊕ κ)))
    (hd : X.Dependence K m z) (hx : InQ3 D F x) (hb : UnitBox.Pattern K b) :
    ∃ q : Index ι κ → ℤ, 0 ≤ q ∧ slack D F q x ≤ 3 * (K.card:ℝ) ∧
      ∀ r, TargetResidue γ r → (∀ i ∈ K, Positive.read D F (realVec r) i = b i) →
        slack D F q (realVec r) < 0 := by
  by_cases ht : ∃ r, TargetResidue γ r ∧ ∀ i ∈ K, Positive.read D F (realVec r) i = b i
  · obtain ⟨r,hr,he⟩ := ht
    obtain ⟨q,hq,ha,hs⟩ := separator g hb (no_face g hm hex hp hi hd hb hr he)
    refine ⟨outside K q,fun a ↦ ?_,(aux_cost g hs x).le.trans ?_,fun r hr he ↦ ?_⟩
    · change (0:ℤ) ≤ outside K q a
      unfold outside
      split
      · exact le_rfl
      exact ha _
    · have hc : 3 * (K.card:ℝ) = ∑ _i ∈ K, (3:ℝ) := by simp [mul_comm]
      rw [hc]
      refine sum_le_sum fun i hi ↦ ?_
      have hu : |diff q i| ≤ 3 := by
        unfold diff
        simp only [realVec_apply]
        have h₁ := abs_le.mp (small g hm hq (i,true))
        have h₂ := abs_le.mp (small g hm hq (i,false))
        have h₃ : 0 ≤ q (i,true) := ha _
        have h₄ : 0 ≤ q (i,false) := ha _
        exact_mod_cast (abs_le.mpr (show -3 ≤ q (i,true) - q (i,false) ∧
          q (i,true) - q (i,false) ≤ 3 by omega))
      have hl : |Positive.read D F x i - b i| ≤ 1 := by
        have := slab.mp hx i
        rcases hb i hi with h|h <;> rw [h,abs_le] <;> push_cast <;> constructor <;> linarith
      refine (le_abs_self _).trans ?_
      rw [abs_mul]
      exact (mul_le_of_le_one_right
        (abs_nonneg _) hl).trans hu
    have ht := aux_cost g hs (realVec r)
    simpa [sum_eq_zero (s := K) (f := fun i ↦ diff q i *
      (Positive.read D F (realVec r) i - b i)) (fun i hi ↦ by rw [he i hi,sub_self,mul_zero])] using ht
  exact ⟨0,le_rfl,by simp [slack,beta,reading],fun r hr he ↦ (ht ⟨r,hr,he⟩).elim⟩

end Modular

end Projection
end GroupOptimization.TrimodularIP.Sites
