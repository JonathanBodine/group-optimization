import GeneralDeltaChallenges.AstraUnits
import GeneralDeltaIP.OddCompute.Results

/-! # The numerator, the denominator and the binary basis from one odd chart -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Astra.Approx

open Matrix Polyhedra IP GroupConstrainedIP GroupSFM GroupSFM.Machine
open scoped Classical

open OddPivot Binary Cap Saturation

variable {r n m D : ℕ} {H : Mat ℤ r n} {I : Fin r → Fin n}


open GroupConstrainedIP.Certificates TrimodularIP.Program

theorem reduced_bounds (v : valid H I) (cap : rho (Cap.rowSpace H) ≤ D) (i : Fin r) (j : Fin n) :
    let a := chart H I i j
    a.num.natAbs ≤ D ∧ 1 ≤ a.den ∧ a.den ≤ D ∧ a.num / (a.den : ℚ) = a := by
  have pres : Presents H (Cap.rowSpace H) := ⟨full_of_valid v,rfl⟩
  have bound := pres.atMost_iff.mp (rho_le_iff.mp cap)
  obtain ⟨nz,ratios⟩ := ratio H I v
  let q := chart H I i j
  let J := Function.update I i j
  have eq : normalized H I * q.num.natAbs = normalized H J * q.den := ratios i j
  have div : q.den ∣ normalized H I := by
    apply q.reduced.symm.dvd_of_dvd_mul_right
    rw [eq]
    exact dvd_mul_left _ _
  have den := Nat.le_of_dvd (Nat.pos_of_ne_zero nz) div
  have num : q.num.natAbs ≤ D := by
    apply Nat.le_of_mul_le_mul_left _ (Nat.pos_of_ne_zero nz)
    rw [eq,mul_comm (normalized H J)]
    exact Nat.mul_le_mul den (bound J)
  exact ⟨num,q.den_pos,den.trans (bound I),Rat.num_div_den q⟩

theorem matrix_map {Ω : Type} {E : Env Ω} {r n : Ω → ℕ}
    {A : ∀ i, Mat ℚ (r i) (n i)} (f : ℚ → ℤ)
    (a : SP E fun i ↦ matrix (A i)) (h : ∀ i j k, A i j k ∈ values D) :
    SP E fun i ↦ .integerMatrix ((A i).map f) := by
  refine a.len.vec fun _ l j ↦ ?_
  have v := (a.pull l).get (i := fun i ↦ i.2) j
  refine v.len.vector fun _ s k ↦ ?_
  exact lookUp (values D) ((v.pull s).entry k)
    (fun i ↦ h i.1.1 i.1.2 i.2) (fun x ↦ (f x : ℚ))

open private Task Task.mk Task.size Task.words Task.src Task.r Task.n Task.H Task.full Task.cap
  from GeneralDeltaIP.OddProgram.Results

theorem smallCharts : SmallCharts := by
  intro D _
  let src := fun i : Task D ↦ RecoverRegular.capSource (Task.H i)
  have hw : Time (@Task.size D) (fun i ↦ (src i).words) :=
    (Task.words.add (.const 6)).mono fun i ↦ by
      simp [src,RecoverRegular.capSource,Value.words,Task.src]; omega
  let E := make (@Task.size D) src hw
  have arg : Act E src := Act.arg _ rfl
  have proc : Computes E fun i ↦ ChartOutput D (Task.H i) := by
    refine Gain.Reading.Core.chooseAct arg.fst arg.snd fun F data ↦ ?_
    obtain ⟨I,out,cert⟩ := compute D (H := Task.H) data (fun i ↦ (Task.full i)) (fun i ↦ (Task.cap i))
    have v := fun i ↦ values_ok (Task.H i) (I i) (cert i).validPivot (Task.cap i)
    have b := matrix_map Rat.num out.snd.fst v
    have d := matrix_map (fun x ↦ (x.den : ℤ)) out.snd.fst v
    exact ⟨_,out.both (b.both d),fun i ↦
      ⟨_,cert i,rfl,reduced_bounds (cert i).validPivot (Task.cap i)⟩⟩
  obtain ⟨_,a,h⟩ := proc
  obtain ⟨q,d,e,run⟩ := Act.finish (N := @Task.size D) (src := src) (h := hw)
    (accept := fun i ↦ ChartOutput D (Task.H i)) a h
  exact ⟨q,d,e,fun H h c ↦ run (Task.mk _ _ H h c)⟩

end GroupOptimization.GeneralDeltaIP.Astra.Approx
