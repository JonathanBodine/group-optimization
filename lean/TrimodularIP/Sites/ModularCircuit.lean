import TrimodularIP.Sites.ModularFace

/-! # Returning one bounded Farkas witness for an empty face -/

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

def both (X : UnitBox (ι ⊕ κ) n) : Matrix (Index ι κ) (Fin n) ℤ :=
  of fun a j ↦ if a.2 then X.Q a.1 j else -X.Q a.1 j

omit [Fintype ι] [Fintype κ] in
theorem eval_both (X : UnitBox (ι ⊕ κ) n) (a : ι ⊕ κ) (e : Bool) (x : Fin n → ℝ) :
    (realMat (both X) *ᵥ x) (a,e) =
      if e then (realMat X.Q *ᵥ x) a else -(realMat X.Q *ᵥ x) a := by
  cases e <;> simp [both,mulVec,dotProduct,realMat,← sum_neg_distrib]

theorem small (g : Physical D F γ X B o) (hm : MassRows D F γ)
    (hq : Circuit (orth (columns (both X))) q) (i : Index ι κ) : |q i| ≤ 3 := by
  have hf : Full (both X) := by
    apply mulVec_injective_iff.mp
    intro x y he
    apply mulVec_injective_iff.mpr (full g hm)
    exact funext fun i ↦ by simpa only [eval_both,ite_true] using congrFun he (i,true)
  have hs : SignedRows (realMat X.Q) (realMat (both X)) := by
    rintro ⟨a,_|_⟩
    · exact ⟨a,-1,by norm_num,fun j ↦ by simp [both,realMat]⟩
    exact ⟨a,1,by norm_num,fun j ↦ by simp [both,realMat]⟩
  have h := circuit_bound (stable_columns (both X)).orth hq i
  rw [← mu_orth (stable_columns (both X)),hf.mu_eq,Circuits.height,normalizedMax] at h
  rw [← Int.natCast_natAbs]
  suffices (q i).natAbs ≤ 3 by exact_mod_cast this
  refine h.trans ((Nat.div_le_self _ _).trans (Finset.sup_le fun f _ ↦ ?_))
  have h' := (g.minor hm).select hs f
  change |(realMat ((both X).submatrix f id)).det| ≤ 3 at h'
  rw [realMat_det,← Int.cast_abs] at h'
  change ((both X).submatrix f id).det.natAbs ≤ 3
  have hh : |((both X).submatrix f id).det| ≤ 3 := by exact_mod_cast h'
  rw [← Int.natCast_natAbs] at hh
  exact_mod_cast hh


theorem stable_farkas (h : Stable V) (b : ι → ℝ) (hn : ¬∃ w ∈ V, w ≤ b) :
    ∃ q, Circuit (orth V) q ∧ 0 ≤ q ∧ realVec q ⬝ᵥ b < 0 := by
  by_contra! hp
  obtain ⟨a,ha,he⟩ := nonneg_dual (V := orth V) (row b)
    (cone_nonneg h.orth _ (fun q hq hn ↦ by
      change 0 ≤ b ⬝ᵥ realVec q
      rw [dotProduct_comm]
      exact hp q hq hn))
  refine hn ⟨b-a,?_,sub_le_self _ ha⟩
  rw [← orth_twice h]
  intro w hw
  rw [sub_dotProduct,he w hw]
  exact sub_self _

def side (X : UnitBox (ι ⊕ κ) n) (K : Finset (ι ⊕ κ)) (b : ι ⊕ κ → ℤ)
    (a : Index ι κ) : ℝ :=
  if a.2 then (if a.1 ∈ K then (b a.1:ℝ) else 1) - X.a a.1
  else X.a a.1 - (if a.1 ∈ K then (b a.1:ℝ) else 0)

theorem separator (g : Physical D F γ X B o) (hb : UnitBox.Pattern K b)
    (hn : ∀ x, ¬ X.Face K b x) :
    ∃ q, Circuit (orth (columns (both X))) q ∧ 0 ≤ q ∧
      ∀ x, realVec q ⬝ᵥ (side X K b - realMat (both X) *ᵥ x) < 0 := by
  have hh : ¬∃ w ∈ columns (both X), w ≤ side X K b := by
    rintro ⟨_,⟨x,rfl⟩,hx⟩
    change realMat (both X) *ᵥ x ≤ side X K b at hx
    have hv (i) : (0 ≤ X.slack x i ∧ X.slack x i ≤ 1) ∧
        (i ∈ K → X.slack x i = b i) := by
      have hl := hx (i,false)
      have hu := hx (i,true)
      unfold UnitBox.slack
      by_cases hi : i ∈ K
      · simp only [eval_both,side,Bool.false_eq_true,ite_false,ite_true,hi] at hu hl
        rcases hb i hi with h|h <;> norm_num [h,hi] at hu hl ⊢ <;>
          constructor <;> first | constructor <;> linarith | linarith
      simp [eval_both,side,hi] at hu hl ⊢
      constructor <;> linarith
    exact hn x ⟨⟨fun i ↦ (hv i).1,by simp [g.free]⟩,fun i ↦ (hv i).2⟩
  obtain ⟨q,hq,ha,hb⟩ := stable_farkas (stable_columns _) _ hh
  refine ⟨q,hq,ha,fun x ↦ ?_⟩
  rw [dotProduct_sub,hq.elementary.mem _ (show realMat (both X) *ᵥ x ∈ columns (both X)
    from ⟨x,rfl⟩),sub_zero]
  exact hb

end Modular

end Projection
end GroupOptimization.TrimodularIP.Sites
