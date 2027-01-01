import GeneralDeltaIP.AstraWalks.SignsLP
import GeneralDeltaIP.Bid.Dual

/-! # Every balancing deletion bounds the optimum of the signed-potential LP -/

noncomputable section
namespace GroupOptimization.GeneralDeltaIP.AstraWalks.Trails
open GeneralDeltaIP.Flow Finset
open scoped Classical

variable {V I U E : Type} {f : I → Dart V} {g : E → Dart U} {a b q : ℕ}

namespace Balance

open Matrix

variable [Fintype I] [Fintype V]

def test (X : Finset I) (η : V → Bool) : Col I V → ℤ
  | .inl i => if i ∈ X then 1 else 0
  | .inr (v,w) => sgn (η v) * sgn (η w)

omit [Fintype V] in
theorem signed_equal {x y : State V} (η : V → Bool) (h : recolor η x = recolor η y) :
    sgn x.2 * sgn (η x.1) = sgn y.2 * sgn (η y.1) := by
  unfold recolor at h
  cases e : x.2 <;> cases g : y.2 <;> cases u : η x.1 <;> cases v : η y.1 <;>
    simp [sgn,e,g,u,v] at h ⊢

theorem feasible (X : Finset I) (η : V → Bool) (h : Direct f η (univ \ X)) :
    (model f).A *ᵥ test X η ≤ (model f).b := by
  rw [← one_smul ℤ (model f).b,primal_iff]
  refine ⟨fun i ↦ by simp [test]; split <;> omega,fun v ↦ ?_,fun v i ↦ ?_⟩
  · cases e : η v <;> simp [test,e,sgn]
  by_cases hi : i ∈ X
  · have a (x : State V) : |sgn x.2 * (sgn (η v) * sgn (η x.1))| = 1 := by
      have norm (b : Bool) : |sgn b| = 1 := by cases b <;> simp [sgn]
      simp [abs_mul,norm]
    simp only [dist,atEnd,test,ite_eq_left hi]
    exact (abs_sub _ _).trans (by rw [a,a]; decide)
  have eq := signed_equal η (h i (mem_sdiff.mpr ⟨mem_univ _,hi⟩))
  simp only [dist,atEnd,test,ite_eq_right hi]
  rw [mul_left_comm _ (sgn (η v)),mul_left_comm (sgn (f i).head.2),eq]
  simp

theorem ok (f : I → Dart V) : (model f).Ok := by
  let u : Col I V → ℤ := test univ (fun _ ↦ false)
  constructor
  · have h := feasible (f := f) univ (fun _ ↦ false) (by simp [Direct])
    refine ⟨fun j ↦ (u j : ℚ),fun i ↦ ?_⟩
    have le : (((model f).A *ᵥ u) i : ℚ) ≤ ((model f).b i : ℚ) := by exact_mod_cast h i
    simpa [mulVec,dotProduct] using le
  intro z hz
  have nn (i) : 0 ≤ z (.inl i) := by
    have e := hz (.inl i)
    simpa [model,entries,mulVec,dotProduct,unit] using e
  simp [model,dotProduct,Fintype.sum_sum_type]
  exact sum_nonneg fun i _ ↦ nn i

variable {Z : FiniteLP.Witness (Row I V) (Col I V)}

def prices (c : (model f).Cert Z) : Price f where
  p := Z.p
  cost e := 8*Z.x (.inl e)
  height v w := 4*Z.x (.inr (v,w))
  pos := by exact_mod_cast c.pos
  nn e := mul_nonneg (by decide) (((primal_iff ..).mp c.primal).1 e)
  root v := mul_le_mul_of_nonneg_left (((primal_iff ..).mp c.primal).2.1 v) (by decide)
  bound v e := by
    have h := ((primal_iff ..).mp c.primal).2.2 v e
    simp only [dist,atEnd] at h
    unfold atEnd
    rw [mul_left_comm _ (4 : ℤ),mul_left_comm (sgn (f e).head.2),← mul_sub,abs_mul]
    norm_num
    omega

theorem costs (c : (model f).Cert Z) {k : ℕ} (X : Finset I) (le : X.card ≤ k)
    (η : V → Bool) (h : Direct f η (univ \ X)) :
    ∑ i, (prices c).cost i ≤ 8*k*(prices c).p := by
  have obj (x : Col I V → ℤ) : (model f).c ⬝ᵥ x = -∑ i, x (.inl i) := by
    simp [model,dotProduct,Fintype.sum_sum_type]
  have u := Stable.Bid.probe c _ (feasible X η h)
  rw [obj,obj] at u
  simp only [test,← sum_filter,filter_mem_eq_inter,univ_inter,sum_const,nsmul_eq_mul,mul_one] at u
  have bound : ∑ i, Z.x (.inl i) ≤ Z.p * (k : ℤ) :=
    le_trans (by rw [mul_neg] at u; exact neg_le_neg_iff.mp u)
      (mul_le_mul_of_nonneg_left (by exact_mod_cast le : (X.card : ℤ) ≤ k) (by positivity))
  simp only [prices,← mul_sum]
  exact (mul_le_mul_of_nonneg_left bound (by decide : (0 : ℤ) ≤ 8)).trans (by ring_nf; exact le_rfl)

end Balance
end GroupOptimization.GeneralDeltaIP.AstraWalks.Trails
