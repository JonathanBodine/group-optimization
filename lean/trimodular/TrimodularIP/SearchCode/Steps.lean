import TrimodularIP.SearchCode.Gap
import TrimodularIP.Algorithm.Transfer

/-! # Testing and taking an odd ray step in rational arithmetic -/

noncomputable section
namespace GroupOptimization.TrimodularIP.UnitBox.Chart

open Matrix Circuits GroupSFM GroupSFM.Machine GroupConstrainedIP Certificates IP Polyhedra Margin
open scoped Classical

variable {n : ℕ} {B : Mat ℤ n n}

def step (B : Mat ℤ n n) (x : Query n) (r : Vec ℤ n) (d : ℚ) : Query n :=
  x + d • ((overQ B)⁻¹ *ᵥ intVec ℚ r)

theorem step_val (hb : B.det ≠ 0) (x : Query n) (r : Vec ℤ n) (d : ℚ) :
    liftQ (step B x r d) = pointAt B (liftQ x) ((d : ℝ) • realVec r) := by
  have hd : IsUnit (overQ B).det := by
    rw [← Lattice.Inverse.detCast,isUnit_iff_ne_zero]; exact_mod_cast hb
  have e : liftQ ((overQ B)⁻¹ *ᵥ intVec ℚ r) = (realMat B)⁻¹ *ᵥ realVec r := by
    apply mulVec_injective_of_det_ne_zero (det_isUnit hb).ne_zero
    rw [mulVec_mulVec,mul_nonsing_inv _ (det_isUnit hb),one_mulVec]
    change realMat B *ᵥ LP.toReal _ = _
    rw [LP.cast_mul]
    change liftQ (overQ B *ᵥ ((overQ B)⁻¹ *ᵥ intVec ℚ r)) = _
    rw [mulVec_mulVec,mul_nonsing_inv _ hd,one_mulVec]
    ext; simp [liftQ,intVec]
  rw [pointAt,mulVec_smul,← e]
  ext j
  simp [step,liftQ]

theorem fullStep (hb : B.det ≠ 0) (x : Query n) (r : Vec ℤ n) :
    liftQ (step B x r 1) = pointAt B (liftQ x) (realVec r) := by
  rw [step_val hb,Rat.cast_one,one_smul]

theorem thirdStep (hb : B.det ≠ 0) (x : Query n) (r : Vec ℤ n) :
    liftQ (step B x r (1/3)) = thirdShift B (liftQ x) r := by
  rw [step_val hb,thirdShift]
  norm_num

section
variable {Ω : Type} {E : Env Ω} {m n : Ω → ℕ}
    {X : ∀ i, UnitBox (Fin (m i)) (n i)} {x : ∀ i, Query (n i)}
    {B : ∀ i, Mat ℤ (n i) (n i)} {w r : ∀ i, Vec ℤ (n i)} {d : Ω → ℚ}

theorem stepCode (hb : SP E (fun i ↦ .mat (overQ (B i)))) (hx : SP E (fun i ↦ .rats (x i)))
    (hr : SP E (fun i ↦ .integerVector (r i))) (hd : SP E (fun i ↦ .rat (d i)))
    (hs : ∀ i, (B i).det ≠ 0) :
    SP E (fun i ↦ .rats (step (B i) (x i) (r i) (d i))) := by
  have v := (inverseCode hb hs).mulVec hr
  refine hx.len.vector fun _ l hj ↦ ?_
  exact ((hx.pull l).entry hj).addQ ((hd.pull l).mulQ ((v.pull l).entry hj))

theorem feasibleCode (h : SP E (fun i ↦ (X i).encoded (w i))) (hx : SP E (fun i ↦ .rats (x i))) :
    SP E (fun i ↦ .bit (decide ((X i).Feasible (liftQ (x i))))) := by
  have hs := slackCode h hx
  have hb := hs.len.all (R := fun i j ↦ 0 ≤ slacks (X i) (x i) j ∧ slacks (X i) (x i) j ≤ 1)
    (fun F l hj ↦ by
      have a := (hs.pull l).entry hj
      exact ((Run.zeroQ F).leQ a).conj (a.leQ (Run.oneQ F)))
  have hf := hs.len.all (R := fun i j ↦ j ∈ (X i).fixed → slacks (X i) (x i) j = 0)
    (fun F l hj ↦ ((h.snd.snd.fst.pull l).get (i := fun i ↦ i.2) hj).imp
      (((hs.pull l).entry hj).eqQ (Run.zeroQ F)))
  refine (hb.conj hf).iff fun i ↦ ?_
  simp only [Feasible,← slacks_eq]
  norm_cast

theorem fullCode (h : SP E (fun i ↦ (X i).encoded (w i))) (hx : SP E (fun i ↦ .rats (x i)))
    (hb : SP E (fun i ↦ .mat (overQ (B i)))) (hr : SP E (fun i ↦ .integerVector (r i)))
    (hd : ∀ i, (B i).det ≠ 0) :
    SP E (fun i ↦ .bit (decide ((X i).Feasible
      (pointAt (B i) (liftQ (x i)) (realVec (r i)))))) :=
  (feasibleCode h (stepCode hb hx hr (.oneQ E) hd)).iff fun i ↦ by rw [fullStep (hd i)]

theorem thirdCode (hb : SP E (fun i ↦ .mat (overQ (B i)))) (hx : SP E (fun i ↦ .rats (x i)))
    (hr : SP E (fun i ↦ .integerVector (r i))) (hd : ∀ i, (B i).det ≠ 0) :
    SP E (fun i ↦ .rats (step (B i) (x i) (r i) (1/3))) :=
  stepCode hb hx hr ((Run.oneQ E).divQ ((Run.literalInt E 3).congr fun _ ↦ by norm_num)
    fun _ ↦ by norm_num) hd

end
end GroupOptimization.TrimodularIP.UnitBox.Chart
