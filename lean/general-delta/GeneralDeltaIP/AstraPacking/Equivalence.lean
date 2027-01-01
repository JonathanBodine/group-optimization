import GeneralDeltaChallenges.AstraPackingEquivalence
import GeneralDeltaIP.AstraPacking.GridPolynomial

/-! # Theorem 17.10. Hyperplane covers, vanishing polynomials and rounding

The unrestricted small-lift and splitting theorems supply two directions
directly. The grid argument proves the linear degree bound even without
a margin.
-/
noncomputable section
namespace GroupOptimization.GeneralDeltaIP.AstraPacking
open Matrix Finset Gain Paper.S7
open scoped Classical

variable {N h r m : ℕ} {G : Type} [AddCommGroup G]
  {T : Matrix (Fin h) (Fin N) ℤ} {W : Matrix (Fin r) (Fin N) ℤ}
  {γ : Fin N → G}

namespace Grid

variable {d k L Q : ℕ} {ε : ℝ}
  {A : Matrix (Fin r) (Fin r) ℤ}

open MvPolynomial

theorem hyperplanes {S : Set (Fin r → ℝ)} (cov : Covered S m) :
    ∃ P : MvPolynomial (Fin r) ℝ, P.totalDegree ≤ m ∧ P ≠ 0 ∧ ∀ x ∈ S, eval x P = 0 := by
  obtain ⟨a,b,nz,h⟩ := cov
  let g (i : Fin m) := form (a i) - C (b i)
  refine ⟨∏ i, g i,?_,?_,?_⟩
  · refine (totalDegree_finsetProd ..).trans ?_
    have e : ∀ i, (g i).totalDegree ≤ 1 := fun i ↦
      (totalDegree_sub ..).trans (max_le (form_degree _) (by simp))
    exact (sum_le_sum (s := univ) (fun i _ ↦ e i)).trans (by simp)
  · apply prod_ne_zero_iff.mpr
    intro i _ he
    have z (x : Fin r → ℝ) : a i ⬝ᵥ x - b i = 0 := by
      simpa [g,form_eval] using congrArg (eval x) he
    have h0 : b i = 0 := by simpa using z 0
    apply nz i
    funext j
    simpa [h0,Pi.single_apply,dotProduct,mul_ite] using z (Pi.single j 1)
  intro x hx
  obtain ⟨i,e⟩ := h x hx
  rw [map_prod]
  exact prod_eq_zero (mem_univ i) (by simp [g,form_eval,e])

theorem covers_of_polynomials (p : Polynomials k d) : Covers k d := by
  intro θ h t m hm
  obtain ⟨H,hH,e⟩ := p θ h t
  refine ⟨H*m,by positivity,?_⟩
  intro N h r T W hr le st marg cov
  obtain ⟨P,u,v,w⟩ := hyperplanes cov
  exact e T W hr le st marg m P hm u v w

theorem of_lift (lift : SmallLift k d) : Polynomials k d := by
  intro _ _ _
  have threshold (i : Fin k) :
      ∃ H : ℝ, 0 < H ∧ ∀ {N h m : ℕ} (T : Matrix (Fin h) (Fin N) ℤ)
        (W : Matrix (Fin (i.val+1)) (Fin N) ℤ), 0 < m → BoundedStack T W d →
        Wide (continuousGains T W) (H*m) → Contains (sites T W univ 1) m := by
    apply whole (Nat.succ_pos _) zero_lt_one
    obtain ⟨ε,L,a,b,c⟩ := lift
    exact ⟨ε,L,a,b,fun T W h ↦ c T W (h.trans i.isLt)⟩
  choose H hH step using threshold
  refine ⟨1+∑ i, H i,add_pos_of_pos_of_nonneg zero_lt_one (sum_nonneg fun i _ ↦ (hH i).le),?_⟩
  intro N h r T W hr le st _ m P hm deg nz z wid
  cases r with
  | zero => omega
  | succ s =>
    let i : Fin k := ⟨s,le⟩
    have smaller : H i ≤ 1 + ∑ j, H j :=
      (single_le_sum (fun a _ ↦ (hH a).le) (mem_univ i)).trans
        (le_add_of_nonneg_left zero_le_one)
    exact gridPoly (step i T W hm st (wid.lower
      (mul_le_mul_of_nonneg_right smaller (Nat.cast_nonneg _)))) deg nz z

end Grid

theorem equivalence : Equivalence := by
  intro k d _ hd
  exact ⟨⟨fun _ ↦ Grid.of_lift (generalLift k d hd),Grid.covers_of_polynomials⟩,
    ⟨fun _ ↦ generalLift k d hd,Grid.of_lift⟩,fun _ ↦ generalSplitting (k+1) d hd⟩

end GroupOptimization.GeneralDeltaIP.AstraPacking