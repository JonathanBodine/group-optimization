import TrimodularIP.SearchCode.ChartCode
import TrimodularIP.Algorithm.Slabs

/-! # Selecting and orienting one loose row and charging the chart -/

noncomputable section
namespace GroupOptimization.TrimodularIP.UnitBox.Chart

open Matrix Circuits GroupSFM GroupSFM.Machine GroupConstrainedIP Certificates IP Polyhedra Margin
open scoped Classical

variable {m n : ℕ} {X : UnitBox (Fin m) n} {x : Query n}
    {B : Mat ℤ n n} {D : Matrix (X.Tight (liftQ x)) (Fin n) ℤ}
    {u H : Vec ℤ n} {p : ℤ}

def row (hl : Nonempty (X.Loose (liftQ x))) : X.Loose (liftQ x) :=
  let h : ∃ j, 0 < X.slack (liftQ x) j ∧ X.slack (liftQ x) j < 1 := nonempty_subtype.mp hl
  ⟨pick h,pick_spec h⟩

def ChargedBy (X : UnitBox (Fin m) n) (x : Query n) (B : Mat ℤ n n)
    (p : ℤ) (H : Vec ℤ n) (i : X.Loose (liftQ x)) :=
  realVec H = (p : ℝ) • (realMat (X.looseMatrix (liftQ x)) * (realMat B)⁻¹) i

theorem loose (h : X.Frame (liftQ x) B D u p) (i : X.Loose (liftQ x)) :
    ∃ H, ChargedBy X x B p H i ∧ ChartTest B (liftQ x) u p H ∧
      ∀ r : Fin n → ℤ, Circuit (columns D) (D *ᵥ r) → |H ⬝ᵥ r| ≤ 3 := by
  have ha : |X.looseSign (liftQ x) i| = 1 := by unfold looseSign; split <;> simp
  obtain ⟨H,e,t,b⟩ := h.looseTest i _ ha
  refine ⟨H, ?_,t,b⟩
  have he : realMat (X.looseMatrix (liftQ x)) i =
      (X.looseSign (liftQ x) i : ℝ) • realMat X.Q i.val := by ext; simp [realMat,looseMatrix]
  unfold ChargedBy
  rw [e, Matrix.mul_apply_eq_vecMul, Matrix.mul_apply_eq_vecMul, he, smul_vecMul,smul_smul]

theorem mass (h : X.Frame (liftQ x) B D u 3) {i : X.Loose (liftQ x)}
    (he : ChargedBy X x B 3 H i) (ht : ChartTest B (liftQ x) u 3 H) :
    MassRows D (X.slabs (liftQ x) B) H ∧
    ∀ y : Vec ℤ n, IntegralPoint (pointAt B (liftQ x) (realVec y)) ↔ TargetResidue H y := by
  obtain ⟨_,γ,hγ,_⟩ := h.thirds ⟨i⟩
  obtain ⟨H',he',_,hu⟩ := h.normalized_row i
  unfold ChargedBy at he
  norm_num at he
  have eq := realVec_injective (he'.trans he.symm)
  subst H'
  refine ⟨⟨⟨i⟩,h.identity,hγ.minors,?_,?_⟩,?_⟩
  · intro l j
    obtain ⟨s,hs⟩ := hγ.residue i j
    obtain ⟨t,ht⟩ := hγ.residue l j
    have hj := congrFun he j
    rw [Pi.smul_apply,smul_eq_mul,realVec_apply] at hj
    refine ⟨t-s,?_⟩
    unfold slabs
    rw [Int.cast_sub]
    linarith
  · by_contra! hn
    exact ht.nonzero (Finset.dvd_sum fun j _ ↦ dvd_mul_of_dvd_left (hn j) _)
  intro y
  rw [pointAt,ht.test,TargetResidue,Int.modEq_iff_dvd]
  rw [Int.modEq_iff_dvd] at hu
  omega

theorem charge_eq (h : X.Frame (liftQ x) B D u p) {i : X.Loose (liftQ x)}
    (he : ChargedBy X x B p H i) :
    intVec ℚ H = ((p : ℚ) * X.looseSign (liftQ x) i) •
      (overQ X.Q i.val ᵥ* (overQ B)⁻¹) := by
  have e : H ᵥ* B = p • (X.looseMatrix (liftQ x)) i := by
    apply realVec_injective
    rw [cast_row_chart, he, smul_vecMul]
    have a : (realMat (X.looseMatrix (liftQ x)) * (realMat B)⁻¹) i ᵥ* realMat B =
        realMat (X.looseMatrix (liftQ x)) i := by
      change ((realMat (X.looseMatrix (liftQ x)) * (realMat B)⁻¹) * realMat B) i = _
      rw [Matrix.mul_assoc,nonsing_inv_mul _ (det_isUnit h.nonsing),Matrix.mul_one]
    rw [a]; ext; simp [realMat]
  have q : intVec ℚ H ᵥ* overQ B = intVec ℚ (H ᵥ* B) := by
    ext; simp [intVec,overQ,vecMul,dotProduct]
  have hd : IsUnit (overQ B).det := by
    rw [← Lattice.Inverse.detCast,isUnit_iff_ne_zero]; exact_mod_cast h.nonsing
  have a : intVec ℚ (p • (X.looseMatrix (liftQ x)) i) =
      ((p : ℚ) * X.looseSign (liftQ x) i) • overQ X.Q i.val := by
    ext; simp [looseMatrix,overQ,intVec,mul_assoc]
  rw [← vecMul_one (intVec ℚ H),← mul_nonsing_inv _ hd, ← vecMul_vecMul, q,e,a,smul_vecMul]

section
variable {Ω : Type} {E : Env Ω} {m n : Ω → ℕ}
    {X : ∀ i, UnitBox (Fin (m i)) (n i)} {x : ∀ i, Query (n i)}
    {B : ∀ i, Mat ℤ (n i) (n i)} {w : ∀ i, Vec ℤ (n i)}
    {D : ∀ i, Matrix ((X i).Tight (liftQ (x i))) (Fin (n i)) ℤ}
    {u H : ∀ i, Vec ℤ (n i)} {p : Ω → ℤ} {j : ∀ i, Fin (m i)}

theorem looseCode (hs : SP E (fun i ↦ .rats (slacks (X i) (x i))))
    (hj : SP E (fun i ↦ .idx (j i).val)) :
    SP E (fun i ↦ .bit (decide (0 < (X i).slack (liftQ (x i)) (j i) ∧
      (X i).slack (liftQ (x i)) (j i) < 1))) := by
  have a := hs.entry hj
  refine (((Run.zeroQ E).ltQ a).conj (a.ltQ (Run.oneQ E))).iff fun i ↦ ?_
  rw [← slacks_eq]; norm_cast

theorem anyLooseCode (hs : SP E (fun i ↦ .rats (slacks (X i) (x i)))) :
    SP E (fun i ↦ .bit (decide (Nonempty ((X i).Loose (liftQ (x i)))))) := by
  have he := hs.len.any (R := fun i j ↦ 0 < (X i).slack (liftQ (x i)) j ∧
      (X i).slack (liftQ (x i)) j < 1)
    (fun A l hj ↦ (looseCode (E := A) (m := fun i ↦ m i.1)
      (n := fun i ↦ n i.1) (X := fun i ↦ X i.1) (x := fun i ↦ x i.1)
      (j := fun i ↦ i.2) (hs.pull l) hj).iff fun _ ↦ Iff.rfl)
  exact he.iff fun _ ↦ nonempty_subtype.symm

theorem rowCode (hs : SP E (fun i ↦ .rats (slacks (X i) (x i))))
    (hl : ∀ i, Nonempty ((X i).Loose (liftQ (x i)))) :
    SP E (fun i ↦ .idx (row (hl i)).val.val) :=
  hs.len.selectIndex (R := fun i j ↦ 0 < (X i).slack (liftQ (x i)) j ∧
      (X i).slack (liftQ (x i)) j < 1)
    (fun i ↦ nonempty_subtype.mp (hl i))
    (fun A l hj ↦ (looseCode (E := A) (m := fun i ↦ m i.1)
      (n := fun i ↦ n i.1) (X := fun i ↦ X i.1) (x := fun i ↦ x i.1)
      (j := fun i ↦ i.2) (hs.pull l) hj).iff fun _ ↦ Iff.rfl)

theorem chargeCode (h : SP E (fun i ↦ (X i).encoded (w i))) (hx : SP E (fun i ↦ .rats (x i)))
    (hb : SP E (fun i ↦ .mat (overQ (B i))))
    (hf : ∀ i, (X i).Frame (liftQ (x i)) (B i) (D i) (u i) (p i))
    (hl : ∀ i, Nonempty ((X i).Loose (liftQ (x i))))
    (he : ∀ i, ChargedBy (X i) (x i) (B i) (p i) (H i) (row (hl i))) :
    SP E (fun i ↦ .integerVector (H i)) := by
  have hs := slackCode h hx
  have hj := rowCode (X := X) (x := x) hs hl
  have ht : SP E (fun i ↦ .bit (decide ((X i).slack (liftQ (x i)) (row (hl i)).val = 1/3))) := by
    refine (((hs.entry hj).mulQ (Run.literalInt E 3)).eqQ (Run.oneQ E)).iff fun i ↦ ?_
    rw [← slacks_eq,eq_div_iff (by norm_num : (3 : ℝ) ≠ 0)]
    norm_cast
  have sg : SP E (fun i ↦ .rat ((X i).looseSign (liftQ (x i)) (row (hl i)))) :=
    (ht.iteQ (.oneQ E) (Run.oneQ E).negQ).congr
      fun i ↦ by simp [looseSign,apply_ite Int.cast]
  have a := (primeCode hb hf).mulQ sg
  have r := h.fst.line hj
  have v := inverseCode hb fun i ↦ (hf i).nonsing
  refine hb.len.vector fun _ l hk ↦ ?_
  refine ((a.pull l).mulQ ((r.pull l).dot ((v.pull l).matrixColumn hk))).congr fun i ↦ ?_
  exact congrArg Value.rat (congrFun (charge_eq (hf _) (he _)).symm i.2)

end
end GroupOptimization.TrimodularIP.UnitBox.Chart
