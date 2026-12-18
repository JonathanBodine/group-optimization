import GroupOptimization.GroupConstrainedIP.Lemmas.Certificates.StrictVal

noncomputable section
namespace GroupOptimization.GroupConstrainedIP.Certificates
open Polyhedra Matrix IP GroupSFM GroupSFM.Machine LP Circuits
open scoped Classical
variable {p n m : ℕ} {A : Mat ℤ p n} {b : Vec ℤ p} {w : Fractions n} {s : LPSolver}

theorem fullOfRank (hr : (overQ A).rank = n) : MinorBounds.Full A := by
  have sum := (overQ A).mulVecLin.finrank_range_add_finrank_ker
  rw [Module.finrank_pi,Fintype.card_fin] at sum
  change (overQ A).rank + _ = _ at sum
  have e : LinearMap.ker (overQ A).mulVecLin = ⊥ :=
    Submodule.finrank_eq_zero.mp (by omega)
  exact (Distance.integer_independent ℚ A).mp (Matrix.mulVec_injective_iff.mp
    (LinearMap.ker_eq_bot.mp e))

theorem standardCircuit {U : Submodule ℝ (Vec ℝ p)} {f : Vec ℤ p} (hf : Circuit U f) :
    MinorBounds.Circuit U f := by
  refine ⟨⟨mt MinorBounds.realVec_eq_zero.mp hf.1,hf.2.1,?_⟩,hf.2.2.1⟩
  rw [MinorBounds.support_realVec]
  exact fun y hy hn ↦ hf.2.2.2 y hn hy

variable {Δ : ℕ}
theorem boundedLift (hr : (overQ A).rank = n) (hA : RankMinors A Δ)
    (f : Vec ℤ p) (hf : Circuit (columns A) f) :
    ∃ (d : Vec ℤ n) (a : ℝ), 0 < a ∧
      (realMat A).mulVecLin (intVec ℝ d) = a • intVec ℝ f ∧
      ∀ i, |(realMat A).mulVecLin (intVec ℝ d) i| ≤ (Δ : ℝ) := by
  obtain ⟨d,a,ha,e,h⟩ := MinorBounds.lift_minors (fullOfRank hr) (standardCircuit hf)
  refine ⟨d,a,ha,(MinorBounds.realVec_mulVec A d).symm.trans e,fun i ↦ ?_⟩
  obtain ⟨g,hg⟩ := h i
  have le : ((A *ᵥ d) i).natAbs ≤ Δ := hg.trans_le (hA _ hr.symm g id)
  change |(realMat A *ᵥ MinorBounds.realVec d) i| ≤ _
  rw [← MinorBounds.realVec_mulVec,MinorBounds.realVec_apply,← Int.cast_abs]
  exact_mod_cast Int.natCast_natAbs ((A *ᵥ d) i) ▸ (show (((A *ᵥ d) i).natAbs : ℤ) ≤ (Δ : ℤ) by exact_mod_cast le)

open StrictIP
theorem agrees (I : Data) (x : Vec ℤ I.n) :
    I.problem.Feasible x ↔ region I.A I.b (intVec ℝ x) ∧ evaluate I.L.γ x = I.L.r := by
  have eq : realMat I.A *ᵥ intVec ℝ x = intVec ℝ (I.A *ᵥ x) :=
    (MinorBounds.realVec_mulVec I.A x).symm
  have le : intVec ℝ (I.A *ᵥ x) ≤ intVec ℝ I.b ↔ I.A *ᵥ x ≤ I.b :=
    forall_congr' fun _ ↦ Int.cast_le
  simp [Data.problem,Inequalities.Feasible,Inequalities.plain,Within,region,eq,le]

end GroupOptimization.GroupConstrainedIP.Certificates
