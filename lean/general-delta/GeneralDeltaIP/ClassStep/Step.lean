import GeneralDeltaIP.ClassStep.Small
import GeneralDeltaIP.ClassStep.Wide

/-!
# The induction step for classes of equation spaces

Fix the width threshold before asking for a pin bound. Then choose a
single modulus for both smaller problems, scaled recovery and batching.
The support of the interior replacement determines which solver applies.
-/

namespace GroupOptimization.GeneralDeltaIP.Gain

open Matrix Finset

theorem classStep : ClassStep := by
  intro P Q a d C hd hc closed split lower other choices
  obtain ⟨B, hb, parts⟩ := split
  let J := modulus (a+1) 1 B d
  have hj : 0 < J :=
    Nat.mul_pos (by omega : 0 < 4 * (a+1+1)) (period_pos (by decide : 0 < 1) hb d)
  obtain ⟨K, hk, recover⟩ := scaledRecovery (a+1) d B C (by omega) hd hb hc
  obtain ⟨c, cases⟩ := choices J hj K hk
  obtain ⟨ε, L, he, hl, small⟩ := ClassStep.small closed lower other c
  let M := (B * B.factorial) * (J * L)
  have hm : 0 < M := Nat.mul_pos (Nat.mul_pos hb (Nat.factorial_pos B)) (Nat.mul_pos hj hl)
  have dl : L ∣ M := dvd_mul_of_dvd_right (dvd_mul_left ..) _
  obtain ⟨q, hq, limit⟩ := ClassStep.dilation hc he
  have pos : 0 < C*q := Nat.mul_pos hc (by omega)
  refine ⟨1 / (2 * ((C*q : ℕ) : ℝ)), M, by positivity, hm, ?_⟩
  intro N h r T W hr frame fit x p box ht hw
  by_cases low : r ≤ a
  · exact small T W hr frame fit dl univ (Or.inl low) x p (by simp [On])
      (fun i ↦ ⟨(box i).1, (box i).2.trans limit⟩) ht hw
  have eq : r = a+1 := by omega
  subst r
  obtain ⟨F, y, face, gain⟩ := frame.interior pos x p box ht hw
  by_cases easy : ClassStep.Simpler Q a c T W F
  · obtain ⟨u, hu, bound, ut, uw⟩ := rescale pos y p face.1 face.2.1 face.2.2 gain
    exact small T W hr frame fit dl F easy u p hu
      (fun i ↦ ⟨(bound i).1, (bound i).2.trans limit⟩) ut uw
  have hard := cases T W frame fit F ⟨y, face⟩
  obtain ⟨scaled, width⟩ := (hard.resolve_left (fun s ↦ easy (.inr (.inl s)))).resolve_left
    (fun s ↦ easy (.inr (.inr s)))
  have sp := parts T W hr frame fit
  have dj : J ∣ M := dvd_mul_of_dvd_right (dvd_mul_right ..) _
  exact ClassStep.wide hq hb sp (dvd_mul_right ..) hm dj gain
    (fun v ↦ recover T W frame sp F scaled width y v face)

end GroupOptimization.GeneralDeltaIP.Gain
