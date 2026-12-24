import TrimodularIP.Sites.HalfBound

/-! # Integral nonnegative tangent forms as sums of physical slacks -/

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

theorem slack_sum (D : Matrix ι (Fin n) ℤ) (F : Matrix κ (Fin n) ℝ)
    (q : Index ι κ → ℤ) (x : Fin n → ℝ) :
    slack D F q x = ∑ a, realVec q a * slack D F (atom a) x := by
  simp only [slack,atom_read,atom_beta]
  simp only [beta,reading,dotProduct,mul_sub,sum_sub_distrib]

theorem slack_nn (hq : 0 ≤ q) (hx : InQ3 D F x) : 0 ≤ slack D F q x := by
  rw [slack_sum]
  refine sum_nonneg (fun a _ ↦ mul_nonneg (by simpa using (show 0 ≤ q a from hq a)) ?_)
  rw [slack,atom_read,atom_beta]
  exact sub_nonneg.mpr ((slab_iff D F x).mp hx a)

theorem slack_atom (D : Matrix ι (Fin n) ℤ) (F : Matrix κ (Fin n) ℝ)
    (a : ι ⊕ κ) (b : Bool) (x : Fin n → ℝ) :
    slack D F (atom (a,b)) x = if b then 1 - read D F x a else read D F x a := by
  rw [slack,atom_read,atom_beta,eval,Positive.read]
  cases a <;> cases b <;> norm_num [rhs,offset]
  ring

def tightSum (D : Matrix ι (Fin n) ℤ) (F : Matrix κ (Fin n) ℝ) (v : Fin n → ℝ)
    (z : ι ⊕ κ → ℤ) : Index ι κ → ℤ :=
  fun a ↦ if read D F v a.1 = (if a.2 then 1 else 0) then z a.1 else 0

omit [Fintype ι] [Fintype κ] in
theorem tightSum_nn (D : Matrix ι (Fin n) ℤ) (F : Matrix κ (Fin n) ℝ) (v : Fin n → ℝ)
    (hn : 0 ≤ z) : 0 ≤ tightSum D F v z := by
  intro a
  change (0:ℤ) ≤ tightSum D F v z a
  unfold tightSum
  split_ifs <;> first | exact hn _ | exact le_rfl

theorem tightSum_slack (D : Matrix ι (Fin n) ℤ) (F : Matrix κ (Fin n) ℝ)
    (v x : Fin n → ℝ) (z : ι ⊕ κ → ℤ) :
    slack D F (tightSum D F v z) x = realVec z ⬝ᵥ T D F v (x-v) := by
  rw [slack_sum,Fintype.sum_prod_type]
  refine sum_congr rfl fun i _ ↦ ?_
  have he : (stacked D F *ᵥ (x-v)) i = read D F x i - read D F v i := by
    simp [Positive.read,mulVec_sub]
  rw [T_eval,he]
  by_cases h0 : read D F v i = 0
  · simp [slack_atom,tightSum,inward,h0]
  by_cases h1 : read D F v i = 1
  · simp [slack_atom,tightSum,inward,h1]
  simp [slack_atom,tightSum,inward,h0,h1]

theorem tangent_dual {m : ℤ} (hc : Chart D F γ v m)
    (hi : ∀ d, LatticeStep (T D F v d) → ∃ k : ℤ, P d = k)
    (hn : ∀ d, TangentRay D F v d → 0 ≤ P d) :
    ∃ z : ι ⊕ κ → ℤ, 0 ≤ z ∧ ∀ d, realVec z ⬝ᵥ T D F v d = P d := by
  obtain ⟨a,ha⟩ := tangent_row hc P
  have hai : IntegralOn (T D F v).range a := by
    intro z hz
    obtain ⟨d,hd⟩ := hz
    rw [← hd,ha]
    exact hi d ⟨z,hd.symm⟩
  obtain ⟨g,_,hg,_,_⟩ := integralSignedMinimum hc.unit hai (le_refl (0:ι ⊕ κ → ℝ))
  have hp (z) (hz : Circuit (T D F v).range z) (h0 : 0 ≤ z) :
      0 ≤ row (realVec g) (realVec z) := by
    obtain ⟨d,hd⟩ := hz.elementary.mem
    change 0 ≤ realVec g ⬝ᵥ _
    rw [hg _ hz.elementary.mem,← hd,ha]
    exact hn d ⟨z,hz,hd,h0⟩
  obtain ⟨b,hb,he⟩ := integral_nonneg_dual hc.unit.dual
    (cone_nonneg hc.unit.stable (row (realVec g)) hp)
  refine ⟨b,hb,fun d ↦ ?_⟩
  have hd : T D F v d ∈ (T D F v).range := ⟨_,rfl⟩
  rw [he _ hd,hg _ hd,ha]

theorem tangent_slacks {m : ℤ} (hc : Chart D F γ v m)
    (hi : ∀ d, LatticeStep (T D F v d) → ∃ k : ℤ, P d = k)
    (hn : ∀ d, TangentRay D F v d → 0 ≤ P d) :
    ∃ q : Index ι κ → ℤ, 0 ≤ q ∧ beta q = -P v ∧ ∀ x, reading D F q x = -P x := by
  obtain ⟨z,hz,he⟩ := tangent_dual hc hi hn
  have hs (x) := tightSum_slack D F v x z
  simp only [slack,he] at hs
  simp only [map_sub] at hs
  have hb := hs 0
  simp [reading] at hb
  exact ⟨_,tightSum_nn D F v hz,hb,fun x ↦ by linarith [hs x]⟩


end Projection
end GroupOptimization.TrimodularIP.Sites
