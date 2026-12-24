import TrimodularIP.Toolkit.Residual
import TrimodularIP.Toolkit.StepCode
import TrimodularIP.Program

/-! # Deterministic conformal decomposition on integral inputs -/

set_option autoImplicit false
noncomputable section

namespace GroupOptimization.TrimodularIP.Toolkit

open Matrix Finset Function Polyhedra IP GroupConstrainedIP Certificates GroupSFM GroupSFM.Machine
open scoped Classical

variable {Ω : Type} {E : Env Ω} {m n : Ω → ℕ}
  {A : ∀ i, Mat ℤ (m i) (n i)} {a b : ∀ i, Vec ℤ (m i)}
  {l u c z : ∀ i, Vec ℤ (n i)}

open RationalTape

theorem width_mono {d : ℕ} {x y : Vec ℤ d} (h : ∀ i, |x i| ≤ |y i|) :
    (Value.integerVector x).width ≤ (Value.integerVector y).width := by
  apply Value.rats_width
  intro i
  refine le_trans ?_ (Value.rats_entry (intVec ℚ y) i)
  have hn : (x i).natAbs ≤ (y i).natAbs := by
    have := h i
    rw [← Int.natCast_natAbs,← Int.natCast_natAbs] at this
    exact_mod_cast this
  simp only [intVec,ratSize,Rat.num_intCast,Rat.den_intCast]
  exact Nat.add_le_add_right (Nat.add_le_add_left (Nat.size_le_size hn) _) _

theorem residualProgram (hA : SP E (fun i ↦ .integerMatrix (A i)))
    (hz : SP E (fun i ↦ .integerVector (z i)))
    (ht : ∀ i, (A i).IsTotallyUnimodular) (he : ∀ i, A i *ᵥ z i = 0)
    {k : Ω → ℕ} (hk : SP E (fun i ↦ .idx (k i))) :
    SP E (fun i ↦ .integerVector (residual (ht i) (he i) (k i)).val) := by
  refine hz.share fun D t hx hw ↦ ?_
  let s := fun i j ↦ Value.integerVector (residual (ht i) (he i) j).val
  refine (hk.pull t).fold (s := s) hx ⟨?_,?_⟩ ?_
  · exact (hx.words.pull (Sigma.fst : Steps k → Ω)).mono fun _ ↦ by
      simp only [s,Value.integerVector,Value.rats_words,le_refl]
  · exact ((hw.pull Sigma.fst).restrict (fun _ _ h ↦ h.1)).mono fun i ↦
      width_mono (residual_bounds (ht i.1) (he i.1) i.2.val).2.1
  intro F f _ hs
  exact afterProgram hs (extractProgram (hA.pull (f.trans t)) hs
    (fun i ↦ ht i.1) (fun i ↦ (residual (ht i.1) (he i.1) i.2.val).property))

theorem directionsProgram (hA : SP E (fun i ↦ .integerMatrix (A i)))
    (hz : SP E (fun i ↦ .integerVector (z i)))
    (ht : ∀ i, (A i).IsTotallyUnimodular) (he : ∀ i, A i *ᵥ z i = 0) :
    SP E (fun i ↦ .integerMatrix (directions (ht i) (he i))) := by
  refine hz.len.vec fun D t hj ↦ ?_
  exact extractProgram (hA.pull t) (residualProgram (hA.pull t) (hz.pull t)
    (fun j ↦ ht j.1) (fun j ↦ he j.1) hj) (fun j ↦ ht j.1)
      (fun j ↦ (residual (ht j.1) (he j.1) j.2.val).property)

theorem coefficientsProgram (hA : SP E (fun i ↦ .integerMatrix (A i)))
    (hz : SP E (fun i ↦ .integerVector (z i)))
    (ht : ∀ i, (A i).IsTotallyUnimodular) (he : ∀ i, A i *ᵥ z i = 0) :
    SP E (fun i ↦ .integerVector (coefficients (ht i) (he i))) := by
  have hq := directionsProgram hA hz ht he
  refine hz.len.vector fun D t hj ↦ ?_
  exact amountProgram (residualProgram (hA.pull t) (hz.pull t)
    (fun j ↦ ht j.1) (fun j ↦ he j.1) hj)
      ((hq.pull t).get (i := fun j ↦ j.2) hj)

theorem decompositionAct (unit : Act E (fun _ ↦ Seed.seed true))
    (hA : Act E (fun i ↦ .integerMatrix (A i)))
    (hz : Act E (fun i ↦ .integerVector (z i)))
    (ht : ∀ i, (A i).IsTotallyUnimodular) (he : ∀ i, A i *ᵥ z i = 0) :
    Act E (fun i ↦ .pair (.integerMatrix (directions (ht i) (he i)))
      (.integerVector (coefficients (ht i) (he i)))) :=
  Program.mapAct unit (hA.pair hz) fun _ h ↦
    (directionsProgram h.fst h.snd ht he).both (coefficientsProgram h.fst h.snd ht he)

end GroupOptimization.TrimodularIP.Toolkit
