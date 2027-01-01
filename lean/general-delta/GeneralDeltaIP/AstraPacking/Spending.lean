import GeneralDeltaIP.AstraPacking.Frame
import GeneralDeltaIP.Localization.Classes
import GeneralDeltaIP.BoxRound.Results

/-! # Charging small global transfers in a weighted family -/

noncomputable section
namespace GroupOptimization.GeneralDeltaIP.AstraPacking.Word
open Matrix Finset Gain
open scoped Classical

variable {N h n e b l : ℕ} {G : Type} [AddCommGroup G]
  {T : Matrix (Fin h) (Fin N) ℤ}
open Packing
variable {A : Arm G} {m q J : ℕ} {t s : Transfer} {z : G}
open Localize

variable {I : Type} [Fintype I] {w : I → ℝ} {τ : I → Transfer} {L : ℕ}

def rare (τ : I → Transfer) (w : I → ℝ) (t : Transfer) (L : ℕ) :=
  (∑ i, if τ i = t then w i else 0) ≤ (L : ℝ)

theorem spend (nn : ∀ i, 0 ≤ w i) (tiny : ∀ i, Tiny (τ i))
    (bal : ∀ i, τ i 0 + τ i 1 + τ i 2 = 0)
    (P : Transfer → Prop) [DecidablePred P] (zero : P 0)
    (low : ∀ t, Root t → ¬ P t → rare τ w t L) :
    (∑ i, if P (τ i) then 0 else w i) ≤ ((roots.card * L : ℕ) : ℝ) := by
  let f i t := if τ i = t ∧ ¬ P t then w i else 0
  calc
    _ ≤ ∑ i, ∑ t ∈ roots, f i t := by
      apply sum_le_sum
      intro i _
      have pos (t) (_ : t ∈ roots) : 0 ≤ f i t := by unfold f; split <;> simp [nn]
      split
      next _ => exact sum_nonneg pos
      next off =>
        have root : Root (τ i) := ⟨tiny i, bal i, fun e ↦ off (e.symm ▸ zero)⟩
        simpa [f,off] using single_le_sum pos (mem_roots.mpr root)
    _ ≤ ∑ _t ∈ roots, (L : ℝ) := by
      rw [sum_comm]
      apply sum_le_sum
      intro t ht
      by_cases mem : P t
      · simp [f,mem]
      · simpa [f,mem,rare] using low t (mem_roots.mp ht) mem
    _ = _ := by simp

theorem roundTrace (x : I → Fin A.n → ℤ) (ok : ∀ i, A.Lift (x i))
    (read : ∀ i, x i ∘ A.σ = τ i) (nn : ∀ i, 0 ≤ w i)
    (load : ∀ j ∈ A.F, ∑ i, w i * (x i j : ℝ) ≤ 1)
    (low : ¬ A.Can ((L : ℤ) • t)) : rare τ w t L := by
  let c i := if τ i = t then w i else 0
  have nn' (i) : 0 ≤ c i := by unfold c; split <;> simp [nn]
  let W := ∑ i, c i
  change W ≤ (L : ℝ)
  by_contra! big
  have pos : 0 < W := lt_of_le_of_lt (Nat.cast_nonneg _) big
  let v := ∑ i, c i • realGain (x i)
  have val (j) : v j = ∑ i, c i * (x i j : ℝ) := by simp [v,Finset.sum_apply,realGain]
  have vk : realMatrix A.E *ᵥ v = 0 := by
    unfold v
    rw [mulVec_sum]
    apply sum_eq_zero
    intro i _
    rw [mulVec_smul,real_image,(ok i).ker]
    ext; simp [realGain]
  let y := ((L : ℝ)/W) • v
  have ker : realMatrix A.E *ᵥ y = 0 := by unfold y; rw [mulVec_smul,vk,smul_zero]
  obtain ⟨u,hu,close⟩ := round_kernel A.tu A.full y ker
  have forced (j) (k : ℤ) (eq : y j = k) : u j = k := by
    have d := close j
    rw [eq,← Int.cast_sub,← Int.cast_abs] at d
    have : |k - u j| < 1 := by exact_mod_cast d
    have := abs_lt.mp this
    omega
  apply low
  refine ⟨u,⟨hu,?_,?_⟩,?_⟩
  · intro j hj
    have nz (i) : 0 ≤ (x i j : ℝ) := by rcases (ok i).bits j hj with h|h <;> simp [h]
    have bounds : 0 ≤ v j ∧ v j ≤ 1 := by
      rw [val]
      refine ⟨sum_nonneg fun i _ ↦ mul_nonneg (nn' i) (nz i),
        (sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right ?_ (nz i)).trans (load j hj)⟩
      unfold c; split <;> simp [nn]
    have up : y j ≤ 1 := mul_le_one₀ ((div_le_one pos).mpr big.le) bounds.1 bounds.2
    have bot : 0 ≤ y j := mul_nonneg (by positivity) bounds.1
    have d := abs_lt.mp (close j)
    have bot' : -1 < (u j : ℝ) := by linarith
    have top' : (u j : ℝ) < 2 := by linarith
    have : -1 < u j := by exact_mod_cast bot'
    have : u j < 2 := by exact_mod_cast top'
    omega
  · intro j hj
    apply forced
    simp [y,val,fun i ↦ (ok i).pins j hj]
  · funext j
    apply forced
    have eq : v (A.σ j) = W * (t j : ℝ) := by
      unfold W
      rw [val,sum_mul]
      apply sum_congr rfl
      intro i _
      by_cases he : τ i = t
      · rw [show x i (A.σ j) = t j from congrFun ((read i).trans he) j]
      · simp [c,he]
    simp only [y,Pi.smul_apply,smul_eq_mul,eq,Int.cast_mul,Int.cast_natCast]
    field_simp

end GroupOptimization.GeneralDeltaIP.AstraPacking.Word
