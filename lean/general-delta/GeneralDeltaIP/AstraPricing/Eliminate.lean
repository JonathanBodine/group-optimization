import GeneralDeltaIP.AstraPricing.Peak
import GroupOptimization.Graphic.GridProgram

/-! # Integer Fourier–Motzkin elimination for the restricted intercept problem -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Astra.Pricing

open Matrix Polyhedra IP GroupConstrainedIP GroupSFM GroupSFM.Machine
open scoped Classical

open Finset

namespace FM

variable {m k : ℕ}

structure Plane (k : ℕ) where
  a : Vec ℤ k
  b : ℤ
  r : ℤ
  pos : 0 < b

abbrev System (m k : ℕ) := Fin m → Plane k

structure Point (k : ℕ) where
  w : Vec ℤ k
  z : ℤ
  d : ℤ
  pos : 0 < d

def Point.value (P : Point k) : ℚ := P.z / (P.d : ℚ)
def Point.vec (P : Point k) : Vec ℚ k := fun i ↦ P.w i / (P.d : ℚ)
def Plane.slack (A : Plane k) (P : Point k) := P.d * A.r - A.b * P.z - A.a ⬝ᵥ P.w
def Plane.eval (A : Plane k) (y : ℚ) (q : Vec ℚ k) :=
  (A.r : ℚ) - A.b * y - intVec ℚ A.a ⬝ᵥ q

def Fit (S : System m k) (y : ℚ) (q : Vec ℚ k) := 0 ≤ y ∧ ∀ i, (S i).eval y q ≤ 0

theorem fit_iff {S : System m k} {P : Point k} :
    Fit S P.value P.vec ↔ 0 ≤ P.z ∧ ∀ i, (S i).slack P ≤ 0 := by
  have dp : (0 : ℚ) < P.d := by exact_mod_cast P.pos
  unfold Fit Point.value
  refine and_congr ((le_div_iff₀ dp).trans (by simp)) (forall_congr' fun i ↦ ?_)
  rw [← mul_le_mul_iff_right₀ dp,mul_zero]
  have e : (P.d : ℚ) * (S i).eval ((P.z : ℚ) / P.d) P.vec = ((S i).slack P : ℚ) := by
    simp only [Plane.eval,Plane.slack,intVec,Point.vec,dotProduct,Int.cast_sub,Int.cast_mul,
      Int.cast_sum,mul_sub,Finset.mul_sum]
    have t (j : Fin k) : (P.d:ℚ) * ((S i).a j * ((P.w j:ℚ) / P.d)) =
        (S i).a j * (P.w j:ℚ) := by field_simp
    simp_rw [t]
    field_simp
  rw [e]
  norm_cast

def Plane.tail (A : Plane (k+1)) : Plane k := ⟨fun j ↦ A.a j.succ,A.b,A.r,A.pos⟩
def Plane.u (A : Plane (k+1)) := A.a 0

def Plane.mix (A B : Plane (k+1)) : Plane k :=
  if A.u = 0 then A.tail
  else if h : 0 < A.u ∧ B.u < 0 then
    ⟨fun j ↦ -B.u * A.tail.a j + A.u * B.tail.a j,
      -B.u * A.b + A.u * B.b, -B.u * A.r + A.u * B.r,
      add_pos (mul_pos (neg_pos.mpr h.2) A.pos) (mul_pos h.1 B.pos)⟩
  else ⟨0,1,0,by decide⟩

def drop (S : System m (k+1)) : System (m*m) k :=
  Graphic.Grid.flat fun i j ↦ (S i).mix (S j)

theorem drop_fit {S : System m (k+1)} {y : ℚ} {q : Vec ℚ (k+1)}
    (h : Fit S y q) : Fit (drop S) y (fun j ↦ q j.succ) := by
  refine ⟨h.1,(Graphic.Grid.forall_pack _).mpr fun i j ↦ ?_⟩
  rw [drop,Graphic.Grid.flat,Graphic.Grid.row_pack,Graphic.Grid.col_pack,Plane.mix]
  have split (l : Fin m) : (S l).tail.eval y (fun a ↦ q a.succ) =
      (S l).eval y q + (S l).u * q 0 := by
    simp [Plane.tail,Plane.u,Plane.eval,dotProduct,intVec,Fin.sum_univ_succ]
    ring
  split
  · rename_i t
    simpa [split,t] using h.2 i
  split
  · rename_i p
    have v := add_nonpos
      (mul_nonpos_of_nonneg_of_nonpos
        (neg_nonneg.mpr (by exact_mod_cast p.2.le : ((S j).u:ℚ) ≤ 0)) (h.2 i))
      (mul_nonpos_of_nonneg_of_nonpos
        (by exact_mod_cast p.1.le : (0:ℚ) ≤ (S i).u) (h.2 j))
    have s := split i
    have t := split j
    simp only [Plane.eval,intVec,dotProduct,Int.cast_add,Int.cast_neg,Int.cast_mul,
      add_mul,Finset.sum_add_distrib,mul_assoc,← Finset.mul_sum] at s t ⊢
    simp only [Plane.eval,intVec,dotProduct] at v
    simp only [Plane.tail] at s t ⊢
    linarith [congrArg (fun x : ℚ ↦ (S i).u * x) t,congrArg (fun x : ℚ ↦ (S j).u * x) s]
  simpa [Plane.eval,intVec] using h.1

theorem compatible {S : System m (k+1)} {P : Point k} (h : Fit (drop S) P.value P.vec) :
    Consistent (fun i ↦ (S i).u) (fun i ↦ (S i).tail.slack P) := by
  have v := (Graphic.Grid.forall_pack _).mp (fit_iff.mp h).2
  simp only [drop,Graphic.Grid.flat,Graphic.Grid.row_pack,Graphic.Grid.col_pack] at v
  constructor
  · intro i e
    simpa only [Plane.mix,ite_eq_left e] using v i i
  intro i j a b
  have t := v i j
  simp only [Plane.mix,ite_eq_right a.ne',dite_eq_left (And.intro a b),Plane.slack,Plane.tail,dotProduct,
    add_mul,Finset.sum_add_distrib,mul_assoc,← Finset.mul_sum] at t ⊢
  linarith

end FM

end GroupOptimization.GeneralDeltaIP.Astra.Pricing
