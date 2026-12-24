import TrimodularIP.Sites.ModularCost

/-! # Quantitative absence of small modular dependencies (§5, sub:origin)

The physical rows need not remain distinct after support restriction.
We work with the original labels throughout, adding an individual test
for each selected row along with one per binary assignment.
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

namespace Modular

variable {X : UnitBox (ι ⊕ κ) n} {B : Matrix (Fin n) (Fin n) ℤ}
    {K : Finset (ι ⊕ κ)} {b : ι ⊕ κ → ℤ} {m : ℤ} {o : Fin n → ℤ}

def bits (K : Finset (ι ⊕ κ)) (a : K → Bool) (i : ι ⊕ κ) : ℤ :=
  if hi : i ∈ K then if a ⟨i,hi⟩ then 1 else 0 else 0

omit [Fintype ι] [Fintype κ] in
theorem pattern (K : Finset (ι ⊕ κ)) (a : K → Bool) : UnitBox.Pattern K (bits K a) := by
  intro i hi
  simp [bits,hi]


theorem tests (g : Physical D F γ X B o) (h : LocalData D F γ I)
    (hex : Excludes D F γ) (hp : m = 2 ∨ m = 3)
    (hi : LinearIndepOn ℝ (realMat X.Q).row (K : Set (ι ⊕ κ)))
    (hd : X.Dependence K m z) (hx : InQ3 D F x) :
    ∃ Q : (K ⊕ (K → Bool)) → Index ι κ → ℤ,
      (∀ a, 0 ≤ Q a ∧ slack D F (Q a) x ≤ 1 + 3 * (K.card:ℝ)) ∧
      ∀ r, PositionRay D r → (∑ i ∈ I, (D *ᵥ r) i) = 1 →
        ∃ a, slack D F (Q a) (realVec (-r)) < 0 := by
  choose Q hQ using fun a ↦ bit_test g h.rows hex hp hi hd hx (pattern K a)
  refine ⟨Sum.elim (fun i ↦ atom (i.val,false)) Q,?_,fun r hr hw ↦ ?_⟩
  · rintro (i|a)
    · refine ⟨atom_nn _,?_⟩
      simp only [Sum.elim_inl,slack_atom,Bool.false_eq_true,ite_false]
      exact (slab.mp hx _).2.trans (le_add_of_nonneg_right (by positivity))
    exact ⟨(hQ a).1,(hQ a).2.1.trans (le_add_of_nonneg_left zero_le_one)⟩
  have ht := neg_target h hw
  by_cases hh : ∀ i ∈ K, 0 ≤ Positive.read D F (realVec (-r)) i
  · let a : K → Bool := fun i ↦ decide (Positive.read D F (realVec (-r)) i.val = 1)
    refine ⟨.inr a,(hQ a).2.2 _ ht (fun i hi ↦ ?_)⟩
    have hu : Positive.read D F (realVec (-r)) i ≤ 1 := by
      cases i with
      | inl i =>
        rw [read_old,← realVec_mulVec,mulVec_neg,realVec_apply,Pi.neg_apply]
        exact_mod_cast (show -(D *ᵥ r) i ≤ 1 by have : 0 ≤ (D *ᵥ r) i := hr.2 i; omega)
      | inr j => exact (neg_reading h.rows hr ht j).2
    have hl := hh i hi
    obtain ⟨k,hk⟩ := integral_read h.rows ht i
    rw [hk] at hu hl
    have hv : k = 0 ∨ k = 1 := by
      have : 0 ≤ k := by exact_mod_cast hl
      have : k ≤ 1 := by exact_mod_cast hu
      omega
    rcases hv with rfl|rfl <;> simp [bits,hi,a,hk]
  push Not at hh
  obtain ⟨i,hi,he⟩ := hh
  exact ⟨.inl ⟨i,hi⟩,by simpa only [Sum.elim_inl,slack_atom,Bool.false_eq_true,ite_false]⟩


def cost (m : ℕ) : ℝ := (m + (2:ℝ)^m) * (78 * (1 + 3*(m:ℝ)))

theorem bound (g : Physical D F γ X B o) (h : LocalData D F γ I)
    (hex : Excludes D F γ) (hp : m = 2 ∨ m = 3)
    (hi : LinearIndepOn ℝ (realMat X.Q).row (K : Set (ι ⊕ κ)))
    (hd : X.Dependence K m z) (hx : InQ3 D F (initial Y))
    (hmin : Minimizes D γ Y I) (hy : ∀ i, 1 ≤ (D *ᵥ Y) i)
    {k : ℕ} (hk : K.card ≤ k) :
    (I.card:ℝ) < thinBound (3 * cost k) 1 := by
  obtain ⟨Q,hQ,hneg⟩ := tests g h hex hp hi hd hx
  let b := ∑ a, lowerPart (Q a)
  have hb : 0 ≤ b := sum_nonneg fun a _ ↦ lower_nn (hQ a).1
  refine thin_price h hex hmin hy hb ?_ (fun r hr hw ↦ ?_)
  · unfold b
    rw [sum_dotProduct,Int.cast_sum]
    calc
      _ ≤ ∑ _a : K ⊕ (K → Bool), 78 * (1 + 3*(K.card:ℝ)) := by
        refine sum_le_sum fun a _ ↦ (lower_cost (hQ a).1 hx).trans ?_
        exact mul_le_mul_of_nonneg_left (hQ a).2 (by norm_num)
      _ = cost K.card := by simp [cost]
      _ ≤ cost k := by unfold cost; gcongr; norm_num
  obtain ⟨a,ha⟩ := hneg r hr hw
  have ht := neg_target h hw
  have hh := lower_hit h.rows hr ht (hQ a).1 ha
  unfold b
  rw [sum_dotProduct]
  exact hh.trans_le (single_le_sum (f := fun a ↦ lowerPart (Q a) ⬝ᵥ (D *ᵥ r))
    (fun i _ ↦ sum_nonneg fun j _ ↦ mul_nonneg (lower_nn (hQ i).1 j) (hr.2 j)) (mem_univ a))

end Modular

end Projection
end GroupOptimization.TrimodularIP.Sites
