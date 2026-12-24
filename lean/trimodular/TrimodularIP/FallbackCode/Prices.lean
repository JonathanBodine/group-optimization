import TrimodularIP.FallbackCode.Interface

/-! # Entrywise price normalization with integer encodings -/

set_option autoImplicit false
noncomputable section
namespace GroupOptimization.TrimodularIP.FallbackCode

open Matrix Circuits GroupSFM GroupSFM.Machine GroupConstrainedIP Certificates IP Polyhedra Margin
open UnitBox TrimodularIP.Positive Finset Function
open scoped Classical

variable {m : ℕ}

def positive (v : Fractions m) : Fractions m :=
  ⟨fun i ↦ |v.num i|,v.den,v.pos⟩

def double (v : Fractions m) : Fractions m :=
  ⟨fun i ↦ v.num i + v.num i,v.den,v.pos⟩

theorem positive_val (v : Fractions m) (i) :
    liftQ (positive v).val i = |liftQ v.val i| := by
  simp [positive,liftQ,Fractions.val,abs_div]

theorem positive_nn (v : Fractions m) : 0 ≤ (positive v).val := by
  intro i
  change 0 ≤ ↑|v.num i| / (v.den i : ℚ)
  positivity

theorem double_val (v : Fractions m) : liftQ (double v).val = (2 : ℝ) • liftQ v.val := by
  ext i
  simp [double,liftQ,Fractions.val,add_div,two_mul]

variable {Ω : Type} {E : Env Ω} {m : Ω → ℕ} {v : ∀ i, Fractions (m i)}

theorem positiveCode (hv : SP E (fun i ↦ .fractions (v i))) :
    SP E (fun i ↦ .fractions (positive (v i))) := by
  refine Run.both (hv.fst.len.vector fun D t hi ↦ ?_) hv.snd
  have x := (hv.fst.pull t).entry hi
  exact (((Run.zeroQ D).leQ x).iteQ x x.negQ).congr fun i ↦ by
    by_cases hh : 0 ≤ (v i.1).num i.2
    · simp [positive,hh,abs_of_nonneg hh]
    simp [positive,hh,abs_of_neg (lt_of_not_ge hh)]

theorem doubleCode (hv : SP E (fun i ↦ .fractions (v i))) :
    SP E (fun i ↦ .fractions (double (v i))) := by
  refine Run.both (hv.fst.len.vector fun D t hi ↦ ?_) hv.snd
  have x := (hv.fst.pull t).entry hi
  exact (x.addQ x).congr fun i ↦ by simp [double]

open Program

theorem mapped {src y : Ω → Value} {α : Type} {out : α → Ω → Value} {P : α → Prop}
    (seed : Binary src (fun _ ↦ Seed.seed true)) (arg : Binary src y)
    (body : ∀ D : Env Ω, SP D y → ∃ a, SP D (out a) ∧ P a) :
    ∃ a, Binary src (out a) ∧ P a := by
  obtain ⟨_,hx⟩ := arg
  let E := binaryEnv src
  let D : Env Ω := ⟨fun _ ↦ silent,E.N,y,E.pre,hx.out.1,hx.out.2⟩
  obtain ⟨a,ha,hp⟩ := body D (Run.arg _)
  obtain ⟨_,run⟩ := Seed.Integral.simulated (ha.integer (fun _ ↦ rfl))
  obtain ⟨_,hu⟩ := seed
  exact ⟨a,⟨_,(hu.pair hx).comp run⟩,hp⟩

end GroupOptimization.TrimodularIP.FallbackCode
