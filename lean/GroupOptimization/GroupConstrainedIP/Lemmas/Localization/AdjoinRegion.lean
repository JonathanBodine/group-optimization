import GroupOptimization.GroupConstrainedIP.Lemmas.Localization.AdjoinSpace
import Challenges.GroupConstrainedIP.IntervalOptimization
noncomputable section
namespace GroupOptimization.GroupConstrainedIP
open Polyhedra Matrix IP GroupSFM GroupSFM.Machine
open scoped Classical
variable {p n : ℕ}

/-- Claim 15.A. Relaxation of (15.1) with the adjoined coordinate displayed separately. -/
def ColumnRelaxed (F : Mat ℤ p n) (a b : Vec ℤ p) (l u : Option ℤ)
    (x : Vec ℚ n) (t : ℚ) :=
  overQ F *ᵥ x + t • intVec ℚ a ≤ intVec ℚ b ∧
  (∀ h, l = some h → (h : ℚ) ≤ t) ∧ (∀ h, u = some h → t ≤ (h : ℚ))

/-- Claim 15.A. The same data as Column.input in Theorem 15.1. The original
L, F, b, c are packed by rowInput as L, F, no lower bounds, upper bounds b, c.
The remaining fields D, a, ct, g, l, u are Column.D, Fₜ, cₜ, γₜ, ℓₜ, uₜ in that order.
Column.input puts D last and γₜ before cₜ. -/
def localizationInput (L : Labelling.{0} n) (F : Mat ℤ p n) (a b : Vec ℤ p) (D : ℕ)
    (c : Fractions n) (ct : Fractions 1) (g : L.G) (l u : Option ℤ) : Value :=
  .pair (rowInput L c F (fun _ ↦ none) (some ∘ b))
    (.pair (.idx D) (.pair (.integerVector a) (.pair (.fractions ct)
      (.pair (.groupIndex L.e g) (.pair (.endpoint l) (.endpoint u))))))

end GroupOptimization.GroupConstrainedIP
end

noncomputable section
namespace GroupOptimization.GroupConstrainedIP.Localization
open Polyhedra Matrix IP GroupSFM GroupSFM.Machine LP Circuits Certificates
open scoped Classical
variable {p n D : ℕ} {F : Mat ℤ p n} {a b : Vec ℤ p} {l u : Option ℤ}

def strips (F : Mat ℤ p n) (a : Vec ℤ p) : Mat ℤ p (n+1) := Matrix.of fun i ↦ attach (F i) (a i)
def edge (n : ℕ) (e : Option ℤ) (s : ℤ) : Mat ℤ 1 (n+1) :=
  Matrix.of fun _ ↦ attach 0 (if e.isSome then s else 0)
def system (F : Mat ℤ p n) (a : Vec ℤ p) (l u : Option ℤ) :=
  stack (strips F a) (stack (edge n l (-1)) (edge n u 1))
def rhs (b : Vec ℤ p) (l u : Option ℤ) :=
  Fin.append b (Fin.append (fun _ : Fin 1 ↦ -l.getD 0) (fun _ : Fin 1 ↦ u.getD 0))

def valid (F : Mat ℤ p n) (a b : Vec ℤ p) (l u : Option ℤ) :=
  region (system F a l u) (rhs b l u)

theorem stackReal {m : ℕ} {A : Mat ℤ p n} {C : Mat ℤ m n} {d : Vec ℤ m} {x : Vec ℝ n} :
    region (stack A C) (Fin.append b d) x ↔ region A b x ∧ region C d x := by
  simp only [region,Pi.le_def,Fin.forall_fin_add,stack_left,stack_right,realMat,Matrix.mulVec,intVec,
    Matrix.map_apply,Fin.append_left,Fin.append_right]

theorem readStrips (F : Mat ℤ p n) (a : Vec ℤ p) (x : Vec ℝ n) (t : ℝ) :
    realMat (strips F a) *ᵥ attach x t = realMat F *ᵥ x + t • intVec ℝ a := by
  ext i
  simpa [strips,realMat,Matrix.mulVec,intVec] using congrFun (read_real F a x t) i.castSucc

theorem side (n : ℕ) (e : Option ℤ) (s : ℤ) (x : Vec ℝ n) (t : ℝ) (i : Fin 1) :
    (realMat (edge n e s) *ᵥ attach x t) i = if e.isSome then s * t else 0 := by
  cases e <;> simp [edge,realMat,Matrix.mulVec,dotProduct,Fin.sum_univ_castSucc]

theorem valid_iff {x : Vec ℝ n} {t : ℝ} :
    valid F a b l u (attach x t) ↔
      realMat F *ᵥ x + t • intVec ℝ a ≤ intVec ℝ b ∧
      (∀ h, l = some h → (h : ℝ) ≤ t) ∧ (∀ h, u = some h → t ≤ (h : ℝ)) := by
  rw [valid,system,rhs,stackReal,stackReal]
  unfold region
  rw [readStrips]
  apply and_congr_right
  intro _
  cases l <;> cases u <;> simp [Pi.le_def,side,intVec]

theorem rat_valid {x : Vec ℚ n} {t : ℚ} :
    valid F a b l u (toReal (attach x t)) ↔ ColumnRelaxed F a b l u x t := by
  have h : toReal (attach x t) = attach (toReal x) (t : ℝ) := by
    ext i;induction i using Fin.lastCases <;> simp [toReal,ratVec]
  have e : realMat F *ᵥ toReal x + (t : ℝ) • intVec ℝ a =
      toReal (overQ F *ᵥ x + t • intVec ℚ a) := by
    rw [cast_mul]
    ext i
    simp [toReal,ratVec,intVec,LP.rational,overQ]
  rw [h,valid_iff,e,ColumnRelaxed]
  refine and_congr (show _ ↔ _ from ?_) (and_congr ?_ ?_)
  · exact (show toReal (intVec ℚ b) = intVec ℝ b from cast_int b) ▸ cast_le
  · exact forall_congr' fun i ↦ imp_congr_right fun _ ↦ by exact_mod_cast Iff.rfl
  exact forall_congr' fun i ↦ imp_congr_right fun _ ↦ by exact_mod_cast Iff.rfl

theorem box (z : Vec ℝ (n+1)) :
    valid F a b l u z ↔ RealIntervals (attach (fun _ : Fin p ↦ none) l) (attach (some ∘ b) u)
      (realMat (border F a) *ᵥ z) := by
  rw [← eta z,valid_iff,read_real]
  simp only [RealIntervals,all,first,last,Function.comp_apply,Option.some.injEq,reduceCtorEq,
    false_implies,forall_const,Pi.le_def,intVec]
  constructor
  · rintro ⟨h,x,y⟩
    exact ⟨⟨fun _ ↦ trivial,x⟩,fun i _ e ↦ e ▸ h i,y⟩
  rintro ⟨⟨_,x⟩,h,y⟩
  exact ⟨fun i ↦ h i _ rfl,x,y⟩

end GroupOptimization.GroupConstrainedIP.Localization
