import TrimodularIP.Algorithm.PackingPrices
import TrimodularIP.Issues.FreeValue
import TrimodularIP.Reduction.Rank

/-! # Which binary readings are covered in Lemma 3.4?

At the end of the proof, "every binary vector Dr" refers to charged
rays. The stronger reading including neutral rays is false even at a
denominator-three vertex of a trimodular unit box. Truncation preserves
the required charged coverage, exactly as in `cover_min_one`.
-/

set_option autoImplicit false
noncomputable section

namespace GroupOptimization.TrimodularIP.Issues.NeutralPrice

open Matrix Circuits Polyhedra IP UnitBox
open scoped Classical

-- Reuse the identity position matrix and the first unit character.
open FreeValue (D γ real_D)

def F : Matrix Unit (Fin 2) ℝ := Matrix.of fun _ ↦ ![1/3,0]
def c : Fin 2 → ℝ := ![1,0]
def r : Fin 2 → ℤ := ![0,1]

theorem mass : MassData D F γ 0 0 := by
  have hm : FullMinorBound (stacked D F) 1 := by
    intro f
    have cases₃ (i : Fin 2 ⊕ Unit) :
        i = .inl 0 ∨ i = .inl 1 ∨ i = .inr () := by
      rcases i with i|u
      · fin_cases i <;> simp
      · simp
    rw [Matrix.det_fin_two]
    simp only [submatrix_apply,id_eq,stacked,real_D]
    rcases cases₃ (f 0) with h|h|h <;> rcases cases₃ (f 1) with g|g|g <;>
      norm_num [h,g,Matrix.one_apply,F,abs_le]
  refine ⟨⟨inferInstance,fun j ↦ ⟨j,fun y ↦ by rw [real_D,one_mulVec]⟩,
    hm.complete zero_le_one ?_,?_,⟨0,by norm_num [γ]⟩⟩,fun _ _ ↦ le_rfl,
    by norm_num [InQ3],by norm_num,?_⟩
  · exact fun j ↦ ⟨.inl j,fun k ↦ by simp [stacked,real_D,Matrix.one_apply]⟩
  · intro i j
    exact ⟨0,by fin_cases j <;> norm_num [F,γ]⟩
  intro y hy ht
  have h := hy.1 0
  rw [real_D,one_mulVec,realVec_apply] at h
  have h' : 0 ≤ y 0 ∧ y 0 ≤ 1 := by exact_mod_cast h
  simp [TargetResidue,γ,dotProduct,Fin.sum_univ_two] at ht
  omega

theorem prices (T : ℕ) : Prices D γ 0 T c := by
  refine ⟨fun i ↦ ?_,fun i ↦ ?_,by simp,?_⟩
  · fin_cases i <;> simp [c]
  · fin_cases i <;> simp [c]
  intro y hy hch
  have hn := hy.2 0
  simp [D] at hn
  simp [Charged,γ,dotProduct,Fin.sum_univ_two] at hch
  have h : (1 : ℤ) ≤ y 0 := by omega
  simpa [D,c,dotProduct,Fin.sum_univ_two] using (show (1 : ℝ) ≤ y 0 by exact_mod_cast h)

theorem neutral : PositionRay D r := by
  unfold PositionRay
  rw [D,one_mulVec]
  refine ⟨⟨⟨?_,?_,?_⟩,?_⟩,?_⟩
  · intro h
    simpa [r] using congrFun h 1
  · refine ⟨realVec r,?_⟩
    change realMat (1 : Matrix (Fin 2) (Fin 2) ℤ) *ᵥ realVec r = realVec r
    rw [← D,real_D,one_mulVec]
  · intro y _ hy hs
    apply Set.Subset.antisymm hs
    intro i hi
    fin_cases i
    · simp [r] at hi
    intro he
    apply hy
    funext j
    fin_cases j
    · by_contra hj
      have := hs (show (0 : Fin 2) ∈ Function.support y from hj)
      simp [r] at this
    exact he
  · decide
  intro i
  fin_cases i <;> simp [r]

/-- The cover is nonvacuous and has zero cost at z = 0, hence is
optimal. Its truncation leaves the second binary ray uncovered. -/
theorem counterexample (T : ℕ) :
    MassData D F γ 0 0 ∧ Prices D γ 0 T c ∧
    c ⬝ᵥ (realMat D *ᵥ 0) = 0 ∧ PositionRay D γ ∧ Charged γ γ ∧
    PositionRay D r ∧ ¬ Charged γ r ∧
    (∀ i, (D *ᵥ r) i = 0 ∨ (D *ᵥ r) i = 1) ∧
    (fun i ↦ min (c i) 1) ⬝ᵥ realVec (D *ᵥ r) = 0 := by
  refine ⟨mass,prices T,by simp,FreeValue.ray,by unfold Charged; decide,neutral,
    by unfold Charged; decide,
    neutral.binary mass.rows.tu,?_⟩
  norm_num [D,c,r,dotProduct,Fin.sum_univ_two]

def X : UnitBox (Fin 3) 2 := ⟨!![3,0; 0,1; 1,0], ![-1,0,0], ∅⟩

/-- Physical coordinates, with the first two slacks as chart coordinates. -/
def point (y : Fin 2 → ℝ) : Fin 2 → ℝ := ![(1 + y 0)/3,y 1]

theorem values (x : Fin 2 → ℝ) : X.slack x = ![3*x 0 - 1,x 1,x 0] := by
  ext i
  fin_cases i <;> norm_num [slack,X,realMat,mulVec,dotProduct,Fin.sum_univ_two]
  ring

theorem physical :
    (overQ X.Q).rank = 2 ∧ RankMinors X.Q 3 ∧
    X.Vertex (point 0) ∧ LeastDenominator (point 0) 3 ∧
    (∀ y, X.slack (point y) =
      ![(realMat D *ᵥ y) 0,(realMat D *ᵥ y) 1,1/3 + (F *ᵥ y) ()]) ∧
    (∀ y : Fin 2 → ℤ, IntegralPoint (point (realVec y)) ↔ TargetResidue γ y) ∧
    (∀ x : Fin 2 → ℤ, ¬ X.Feasible (realVec x)) := by
  have hf : Full X.Q := by
    rw [Full,← mulVec_injective_iff]
    intro x y he
    have h0 := congrFun he 0
    have h1 := congrFun he 1
    norm_num [realMat,X,mulVec,dotProduct,Fin.sum_univ_two] at h0 h1
    ext i
    fin_cases i <;> simp <;> linarith
  refine ⟨Short.rank_of_full hf,Short.rank_minors hf ?_,?_,?_,?_,?_,?_⟩
  · intro f
    change |(X.Q.submatrix f id).det| ≤ 3
    rw [Matrix.det_fin_two]
    simp only [submatrix_apply,id_eq]
    generalize f 0 = i
    generalize f 1 = j
    fin_cases i <;> fin_cases j <;> norm_num [X]
  · refine ⟨⟨fun i ↦ ?_,by simp [X]⟩,fun d hp hn ↦ ?_⟩
    · rw [values]
      fin_cases i <;> norm_num [point]
    have hp0 := (hp.1 0).1
    have hn0 := (hn.1 0).1
    have hp1 := (hp.1 1).1
    have hn1 := (hn.1 1).1
    norm_num [values,point] at hp0 hn0 hp1 hn1
    change 1 ≤ 3 * (1/3 + d 0) at hp0
    change 1 ≤ 3 * (1/3 - d 0) at hn0
    change 0 ≤ d 1 at hp1
    change d 1 ≤ 0 at hn1
    ext i
    fin_cases i <;> simp <;> linarith
  · refine ⟨by decide,⟨γ,?_⟩,?_⟩
    · ext i
      fin_cases i <;> norm_num [γ,point]
    rintro d ⟨a,ha⟩
    refine ⟨a 0,?_⟩
    have he := congrFun ha 0
    norm_num [point] at he
    exact_mod_cast (show (d : ℝ) = 3 * a 0 by linarith)
  · intro y
    rw [values,real_D,one_mulVec]
    ext i
    fin_cases i <;> norm_num [point,F,mulVec,dotProduct,Fin.sum_univ_two] <;> ring
  · intro y
    simp only [TargetResidue,γ,dotProduct,Fin.sum_univ_two]
    norm_num
    constructor
    · rintro ⟨a,ha⟩
      have he := congrFun ha 0
      norm_num [point] at he
      have e : 3 * a 0 = 1 + y 0 := by
        exact_mod_cast (show (3:ℝ) * a 0 = 1 + y 0 by linarith)
      omega
    rintro ⟨m,hm⟩
    refine ⟨![m+1,y 1],?_⟩
    ext i
    fin_cases i <;> norm_num [point]
    linarith [show (y 0 : ℝ) - 2 = 3 * m by exact_mod_cast hm]
  intro x hx
  have e := hx.1 0
  rw [values] at e
  norm_num at e
  have h : (1:ℤ) ≤ 3*x 0 ∧ 3*x 0 ≤ 2 := by exact_mod_cast e
  omega


end GroupOptimization.TrimodularIP.Issues.NeutralPrice
