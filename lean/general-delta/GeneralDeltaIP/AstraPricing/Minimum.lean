import GeneralDeltaIP.AstraPricing.Eliminate

/-! # Lifting a least intercept without a column rank assumption -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Astra.Pricing

open Matrix Polyhedra IP GroupConstrainedIP GroupSFM GroupSFM.Machine
open scoped Classical

open Finset

namespace FM

variable {m k : ℕ}

def extend (S : System m (k+1)) (P : Point k) := between
    (fun i ↦ (S i).u) (fun i ↦ (S i).tail.slack P)

def restore (S : System m (k+1)) (P : Point k) : Point (k+1) :=
  let R := extend S P
  ⟨Fin.cons R.n (fun j ↦ R.d * P.w j),R.d * P.z,R.d * P.d,mul_pos R.pos P.pos⟩

theorem restore_fit {S : System m (k+1)} {P : Point k}
    (h : Fit (drop S) P.value P.vec) :
    Fit S (restore S P).value (restore S P).vec := by
  rw [fit_iff]
  refine ⟨mul_nonneg (extend S P).pos.le (fit_iff.mp h).1,fun i ↦ ?_⟩
  have b := fits _ _ (compatible h) i
  change (S i).tail.slack P * (extend S P).d ≤ (extend S P).n * (S i).u at b
  have t : (S i).a ⬝ᵥ (restore S P).w =
      (S i).u * (extend S P).n + (extend S P).d * ((S i).tail.a ⬝ᵥ P.w) := by
    simp only [restore,Plane.u,Plane.tail,dotProduct,Fin.sum_univ_succ,Fin.cons_zero,
      Fin.cons_succ,Finset.mul_sum]
    congr 1
    exact sum_congr rfl fun _ _ ↦ by ring
  rw [Plane.slack,t]
  simp only [restore,Plane.slack,Plane.tail] at b ⊢
  linarith

theorem restore_value (S : System m (k+1)) (P : Point k) :
    (restore S P).value = P.value := by
  have pos : (0:ℚ) < (extend S P).d := by exact_mod_cast (extend S P).pos
  simp only [Point.value,restore,Int.cast_mul,mul_div_mul_left _ _ pos.ne']

def lowest (S : System m 0) : Point 0 :=
  let R := ceilZero (fun i ↦ (S i).b) (fun i ↦ (S i).r)
  ⟨0,R.n,R.d,R.pos⟩

def solve : (k : ℕ) → {m : ℕ} → System m k → Point k
  | 0,_,S => lowest S
  | k+1,_,S => restore S (solve k (drop S))

theorem correct (S : System m k) :
    Fit S (solve k S).value (solve k S).vec ∧
    ∀ y q, Fit S y q → (solve k S).value ≤ y := by
  induction k generalizing m with
  | zero =>
    let u := fun i ↦ (S i).b
    let w := fun i ↦ (S i).r
    let R := ceilZero u w
    obtain ⟨a,b,c⟩ := best u w
    rw [solve]
    constructor
    · refine fit_iff.mpr ⟨a,fun i ↦ ?_⟩
      have t := b i (S i).pos
      change R.d * (S i).r - (S i).b * R.n - (S i).a ⬝ᵥ 0 ≤ 0
      rw [dotProduct_zero]
      change (S i).r * R.d ≤ R.n * (S i).b at t
      linarith
    intro y q h
    change (R.n : ℚ) / R.d ≤ y
    rw [div_le_iff₀ (by exact_mod_cast R.pos : (0:ℚ) < R.d)]
    rcases c with e | ⟨i,e,f⟩
    · change R.n = 0 at e
      rw [e,Int.cast_zero]
      exact mul_nonneg h.1 (by exact_mod_cast R.pos.le)
    change R.n = (S i).r at e
    change R.d = (S i).b at f
    rw [e,f]
    simpa [Plane.eval,dotProduct,sub_nonpos,mul_comm] using h.2 i
  | succ k ih =>
    rw [solve]
    obtain ⟨h,b⟩ := ih (drop S)
    exact ⟨restore_fit h,fun y q hq ↦ (restore_value _ _).trans_le (b y _ (drop_fit hq))⟩

end FM

end GroupOptimization.GeneralDeltaIP.Astra.Pricing
