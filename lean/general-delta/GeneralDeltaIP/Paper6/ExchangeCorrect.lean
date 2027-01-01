import GeneralDeltaIP.Paper6.Round
import GeneralDeltaIP.Paper6.SlotCode
import TrimodularIP.Toolkit.Rational

/-! # Initial denominator clearing and the final two-sided estimate -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Paper.S6.Peel

open Matrix Polyhedra IP GroupSFM GroupSFM.Machine GroupConstrainedIP Certificates Circuits
open TrimodularIP.Program
open private exchanged from GeneralDeltaIP.Paper6.Exchange

variable {m n Δ : ℕ} {A : Mat ℤ m n}

def start (v : Fractions n) (z : Vec ℤ n) : State n :=
  ⟨(factor v : ℤ) • z - clearVec v, factor v, by exact_mod_cast positive v⟩

theorem initial (v : Fractions n) (z : Vec ℤ n) (A : Mat ℤ m n) :
    value A (start v z) =
      (realMat A *ᵥ intVec ℝ z) - realMat A *ᵥ ratVec ℝ v.val := by
  have e : realVec (start v z).u = (factor v : ℝ) • (intVec ℝ z - ratVec ℝ v.val) := by
    have c := TrimodularIP.Toolkit.clear_real v
    ext i
    have d := congrFun c i
    simp only [start, intVec,ratVec,Pi.smul_apply,Pi.sub_apply,realVec_apply,
      smul_eq_mul,Int.cast_mul,Int.cast_natCast,Int.cast_sub] at d ⊢
    rw [d,mul_sub]
  have p : (factor v : ℝ) ≠ 0 := by exact_mod_cast (positive v).ne'
  rw [value,realVec_mulVec,e,mulVec_smul,mulVec_sub]
  change (((factor v : ℤ) : ℝ))⁻¹ • _ = _
  rw [Int.cast_natCast,inv_smul_smul₀ p]

theorem along_value {x : State n} {y : Vec ℤ m} (h : Along y (A *ᵥ x.u)) :
    Distance.Conforms (realVec y) (value A x) := by
  have p : 0 < (x.d : ℝ)⁻¹ := inv_pos.mpr (by exact_mod_cast x.pos)
  intro i
  simp only [value,Pi.smul_apply,smul_eq_mul,realVec_apply]
  constructor
  · intro e
    exact Int.cast_eq_zero.mpr (h.1 i (Int.cast_eq_zero.mp ((mul_eq_zero.mp e).resolve_left p.ne')))
  rw [mul_left_comm]
  exact mul_nonneg p.le (by exact_mod_cast h.2 i)

theorem image_ok (C : Covering A Δ) (x : State n) (j : Fin n) :
    Distance.Conforms (realVec (A *ᵥ vectors C x j)) (value A x) ∧
    ∀ i, |realVec (A *ᵥ vectors C x j) i| ≤ (Δ : ℝ) := by
  have h := chooseRay_ok C (residual C x j.val).u
  refine ⟨along_value (h.1.trans (residual_along C x _)),fun i ↦ ?_⟩
  rw [realVec_apply,← Int.cast_abs,← Int.natCast_natAbs]
  exact_mod_cast h.2.1 i

def answer (L : Labelling.{0} n) (V : Mat ℤ n n) (c : Vec ℤ n) :=
  combine V c (Prune.retain L.m c (fun j ↦ evaluate L.γ (V j)))

theorem correct (h : BlockBound A Δ) (C : Covering A Δ)
    (L : Labelling.{0} n) (φ : Vec ℤ n →+ L.G) (lab : ∀ x, φ x = evaluate L.γ x)
    (v : Fractions n) (z : Vec ℤ n) :
    GoodExchange A Δ φ (ratVec ℝ v.val) z
      (answer L (vectors C (start v z)) (counts C (start v z))) := by
  let x := start v z
  let P := Distance.image (realMat A).mulVecLin
  let y := answer L (vectors C x) (counts C x)
  let _ := Fintype.ofEquiv _ L.e
  have eq (d : Vec ℤ n) : P d = realVec (A *ᵥ d) := (realVec_mulVec A d).symm
  have ok := round L.e P φ (vectors C x) (counts C x) (fun j ↦ scale C x j.val)
    (value A x) h.pos h.delta (fun j ↦ by rw [eq]; exact (image_ok C x j).1)
    (fun j ↦ by rw [eq]; exact (image_ok C x j).2)
    (counts_spec C x) (by simp_rw [eq]; exact expansion C x)
  have e : value A x = (realMat A *ᵥ intVec ℝ z) - realMat A *ᵥ ratVec ℝ v.val :=
    initial _ _ _
  simp only [lab,e] at ok
  obtain ⟨hy,hp,hr,hm⟩ := ok
  have sub : intVec ℝ (z-y) = intVec ℝ z - intVec ℝ y := by ext; simp [intVec]
  change GoodExchange A Δ φ (ratVec ℝ v.val) z y
  refine ⟨(lab y).trans hy,fun i ↦ ?_,fun i ↦ ?_⟩
  · rw [sub,mulVec_sub,mulVec_sub,sub_right_comm]
    exact hm i
  rw [sub,mulVec_add,mulVec_sub]
  exact exchanged hp hr i

end GroupOptimization.GeneralDeltaIP.Paper.S6.Peel
