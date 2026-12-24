import TrimodularIP.Sites.Origin

/-! # The common point and its grid under change of chart -/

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

structure CommonPoint (D : Matrix ι (Fin n) ℤ) (F : Matrix κ (Fin n) ℝ)
    (μ : Fin n → ℝ) : Prop where
  interior : ∀ a, 1/78 ≤ slack D F (atom a) μ
  grid : Grid D F 234 μ

theorem CommonPoint.feasible (c : CommonPoint D F μ) : InQ3 D F μ :=
  slab_atoms.mpr fun a ↦ le_trans (by norm_num) (c.interior a)

theorem CommonPoint.position (c : CommonPoint D F μ) (i : ι) :
    1/78 ≤ (realMat D *ᵥ μ) i := by
  simpa only [slack_atom,Bool.false_eq_true,ite_false,read_old] using c.interior (.inl i,false)

theorem CommonPoint.change (c : CommonPoint D F μ) (f : Change D F D' F' v)
    (he : f.point x = μ) : CommonPoint D' F' x := by
  refine ⟨fun a ↦ ?_,(f.grid _ _).mpr (by rw [he];exact c.grid)⟩
  obtain ⟨b,hb⟩ := f.forward a
  rw [hb,← Change.point,he]
  exact c.interior _

theorem CommonPoint.scale (c : CommonPoint D F μ) (hm : MassRows D F γ) :
    ∃ Y : Fin n → ℤ, realVec Y = (234:ℝ) • μ ∧
      (∀ i, 1 ≤ (D *ᵥ Y) i ∧ (D *ᵥ Y) i ≤ 234) ∧
      ∀ i, |(stacked D F *ᵥ realVec Y) i| ≤ 234 := by
  obtain ⟨Y,hY⟩ := grid_point c.grid hm
  norm_num at hY
  refine ⟨Y,hY,fun i ↦ ?_,fun i ↦ ?_⟩
  · have he : ((D *ᵥ Y) i:ℝ) = 234 * (realMat D *ᵥ μ) i := by
      change realVec (D *ᵥ Y) i = _
      rw [realVec_mulVec,hY,mulVec_smul,Pi.smul_apply,smul_eq_mul]
    have hl := c.position i
    have hu := (c.feasible.1 i).2
    exact_mod_cast (show 1 ≤ ((D *ᵥ Y) i:ℝ) ∧ ((D *ᵥ Y) i:ℝ) ≤ 234 by
      constructor <;> linarith)
  rw [hY,mulVec_smul,Pi.smul_apply,smul_eq_mul]
  have h0 := slab.mp c.feasible i
  unfold Positive.read at h0
  have he : 0 ≤ offset i ∧ offset i ≤ 1 := by cases i <;> norm_num [offset]
  exact abs_le.mpr ⟨by linarith,by linarith⟩

def initial (Y : Fin n → ℤ) := (1/78:ℝ) • realVec Y

theorem initial_common (hm : MassRows D F γ)
    (hy : ∀ i, 1 ≤ (D *ᵥ Y) i ∧ (D *ᵥ Y) i ≤ 13)
    (hf : ∀ j, |(F *ᵥ realVec Y) j| ≤ 13) : CommonPoint D F (initial Y) := by
  constructor
  · rintro ⟨i|j,b⟩
    · rw [slack_atom,read_old,initial,mulVec_smul,Pi.smul_apply,smul_eq_mul,
        ← realVec_mulVec,realVec_apply]
      have he : 1 ≤ ((D *ᵥ Y) i:ℝ) ∧ ((D *ᵥ Y) i:ℝ) ≤ 13 := by exact_mod_cast hy i
      split <;> linarith
    rw [slack_atom,read_loose,initial,mulVec_smul,Pi.smul_apply,smul_eq_mul]
    split <;> linarith [abs_le.mp (hf j)]
  apply grid_iff.mpr
  rintro (i|j)
  · refine ⟨3 * (D *ᵥ Y) i,?_⟩
    rw [read_old,initial,mulVec_smul,Pi.smul_apply,smul_eq_mul,← realVec_mulVec,realVec_apply]
    push_cast
    ring
  obtain ⟨k,hk⟩ := residue_eval hm.rounding Y j
  refine ⟨78 + γ ⬝ᵥ Y + 3*k,?_⟩
  rw [read_loose,initial,mulVec_smul,Pi.smul_apply,smul_eq_mul]
  push_cast
  linarith

theorem Global.common (G : Global h μ) : CommonPoint D F μ :=
  ⟨G.interior,by simpa only [Grid,Int.cast_ofNat] using G.grid⟩

theorem Global.scaled (G : Global h μ) :
    ∃ Y : Fin n → ℤ, realVec Y = (234:ℝ) • μ ∧
      (∀ i, 1 ≤ (D *ᵥ Y) i ∧ (D *ᵥ Y) i ≤ 234) ∧
      (∀ i, |(stacked D F *ᵥ realVec Y) i| ≤ 234) ∧ Minimizes D γ Y I := by
  obtain ⟨Y,he,hy,hb⟩ := G.common.scale h.rows
  refine ⟨Y,he,hy,hb,fun H hH ↦ ?_⟩
  obtain ⟨q,hq,hq'⟩ := admissible_candidate h.rows G.excludes hH
  have ht := G.minimum 0 q hq
  rw [hq',← total_eval] at ht
  apply Int.cast_le (R := ℝ) |>.mp
  rw [← realVec_dot,← realVec_dot,he,dotProduct_smul,dotProduct_smul,smul_eq_mul,smul_eq_mul]
  exact mul_le_mul_of_nonneg_left ht (by norm_num)


end Projection
end GroupOptimization.TrimodularIP.Sites
