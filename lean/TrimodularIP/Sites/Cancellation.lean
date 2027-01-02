import TrimodularIP.Sites.TargetFiber
import TrimodularIP.Sites.Orthogonal

/-! # Minimal projected inequalities from orthogonal circuits -/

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

theorem orth_twice (h : Stable V) : orth (orth V) = V := by
  have dim {U : Submodule ℝ (ι → ℝ)} (hu : Stable U) :
      Module.finrank ℝ U + Module.finrank ℝ (orth U) = Fintype.card ι := by
    obtain ⟨_,A,_,rfl⟩ := hu.frame
    exact orth_dim A
  symm
  refine Submodule.eq_of_le_of_finrank_le (fun x hx y hy ↦ ?_) ?_
  · rw [dotProduct_comm]
    exact hy x hx
  · have := dim h
    have := dim h.orth
    omega

theorem farkas (h : UnitSpace V) (b : ι → ℝ) :
    (∃ w ∈ V, w ≤ b) ↔ ∀ q, Circuit (orth V) q → 0 ≤ q → realVec q ⬝ᵥ b ≥ 0 := by
  constructor
  · rintro ⟨w,hw,hb⟩ q hq hn
    rw [← hq.elementary.mem w hw]
    exact sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hb i)
      (show 0 ≤ realVec q i by simpa using (show 0 ≤ q i from hn i))
  intro hp
  obtain ⟨a,ha,he⟩ := nonneg_dual (V := orth V) (row b)
    (cone_nonneg h.stable.orth _ (fun q hq hn ↦ by
      change 0 ≤ b ⬝ᵥ realVec q
      rw [dotProduct_comm]
      exact hp q hq hn))
  refine ⟨b-a,?_,sub_le_self _ ha⟩
  rw [← orth_twice h.stable]
  intro w hw
  rw [sub_dotProduct,he w hw]
  exact sub_self _

variable [Fintype κ]

/-- A support-minimal cancellation with nonnegative primitive multipliers. -/
def Cancellation (D : Matrix ι (Fin n) ℤ) (F : Matrix κ (Fin n) ℝ) (I : Finset ι)
    (q : Index ι κ → ℤ) : Prop :=
  Circuit (orth (freeSpace D F I)) q ∧ 0 ≤ q

variable {q : Index ι κ → ℤ}

theorem binary (h : LocalData D F γ I) (hq : Cancellation D F I q) (a : Index ι κ) :
    q a = 0 ∨ q a = 1 := by
  have := abs_le.mp ((free_unit h).dual.unit q hq.1 a)
  have hn : 0 ≤ q a := hq.2 a
  omega

def beta (q : Index ι κ → ℤ) : ℝ := realVec q ⬝ᵥ rhs

def reading (D : Matrix ι (Fin n) ℤ) (F : Matrix κ (Fin n) ℝ) (q : Index ι κ → ℤ)
    (y : Fin n → ℝ) := realVec q ⬝ᵥ (rows D F *ᵥ y)

theorem same (hq : Cancellation D F I q) {x y : Fin n → ℝ}
    (he : ∀ i ∈ I, (realMat D *ᵥ x) i = (realMat D *ᵥ y) i) :
    reading D F q x = reading D F q y := by
  have hk : x-y ∈ kernel D I := mem_kernel.mpr fun i hi ↦ by
    rw [mulVec_sub,Pi.sub_apply,he i hi,sub_self]
  have hz := hq.1.elementary.mem _ (show rows D F *ᵥ (x-y) ∈ freeSpace D F I from ⟨_,hk,rfl⟩)
  rw [mulVec_sub,dotProduct_sub] at hz
  exact sub_eq_zero.mp hz

theorem projection_iff (h : LocalData D F γ I) (x : Fin n → ℝ) :
    Feasible D F I (realMat D *ᵥ x) ↔
      ∀ q, Cancellation D F I q → reading D F q x ≤ beta q := by
  let b := rhs - rows D F *ᵥ x
  have he : Feasible D F I (realMat D *ᵥ x) ↔ ∃ w ∈ freeSpace D F I, w ≤ b := by
    constructor
    · rintro ⟨y,hy,hi⟩
      have hk : y-x ∈ kernel D I := mem_kernel.mpr fun i h ↦ by
        rw [mulVec_sub,Pi.sub_apply,hi i h,sub_self]
      refine ⟨_,⟨_,hk,rfl⟩,?_⟩
      rw [mulVecLin_apply,mulVec_sub]
      exact sub_le_sub ((slab_iff D F y).mp hy) le_rfl
    rintro ⟨_,⟨w,hw,rfl⟩,hb⟩
    refine ⟨w+x,(slab_iff _ _ _).mpr ?_,fun i hi ↦ ?_⟩
    · rw [mulVec_add]
      exact add_le_of_le_sub_right hb
    rw [mulVec_add,Pi.add_apply,mem_kernel.mp hw i hi,zero_add]
  rw [he,farkas (free_unit h)]
  simp only [b,dotProduct_sub,ge_iff_le,sub_nonneg,Cancellation,beta,reading,and_imp]

theorem zero_beta (hq : Cancellation D F I q) (hb : beta q = 0)
    (x : Fin n → ℝ) (hx : 0 ≤ realMat D *ᵥ x) : reading D F q x ≤ 0 := by
  have hn (a) : 0 ≤ realVec q a * rhs a :=
    mul_nonneg (show 0 ≤ realVec q a by simpa using (show 0 ≤ q a from hq.2 a)) (rhs_nonneg _)
  have hz (a) : realVec q a * rhs a = 0 := (sum_eq_zero_iff_of_nonneg
    (fun a _ ↦ hn a)).mp hb a (mem_univ a)
  apply sum_nonpos
  intro a _
  rcases mul_eq_zero.mp (hz a) with he|he
  · rw [he,zero_mul]
  apply mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ realVec q a by simpa using (show 0 ≤ q a from hq.2 a))
  rw [eval]
  rcases a with ⟨i|i,b⟩ <;> cases b <;> norm_num [rhs] at he
  exact neg_nonpos.mpr (hx i)

end Projection
end GroupOptimization.TrimodularIP.Sites
