import GeneralDeltaIP.FlowCertificate.Shore

/-! # Removing a unit of height without increasing other gradients -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Flow.Cone.Tariff

open Finset Matrix
open scoped Classical

open FiniteLP

variable {V I : Type} [LinearOrder V] [Fintype V] [Fintype I]
  {f : I → Dart V} {c : I → ℤ} {trial : Bool} {Z : Witness (Row I) (Col V I)}

variable {x : Col V I → ℤ} {e : I} {a : ℤ}

def lower (f : I → Dart V) (x : Col V I → ℤ) (e : I) (a : ℤ) (p : V → ℤ) :=
  point (rate x) (price x + p)
    (fun i ↦ if i = e then level x e - flag (cut x e a) else level x i)
    (fun i ↦ if i = e then charge x e - bill (cut x e a) f e else charge x i)

omit [Fintype I] in
theorem gradient (x : Col V I → ℤ) (e : I) (a : ℤ) (d : Dart V) :
    |(level x e - flag (cut x e a)) (low d) - (level x e - flag (cut x e a)) (high d)| =
    |level x e (low d) - level x e (high d)| -
      if crosses (cut x e a) d then 1 else 0 := by
  rw [cross_axis]
  simp only [Pi.sub_apply,flag,cut,mem_filter,mem_univ,true_and,abs_eq_max_neg]
  split_ifs <;> omega

omit [Fintype I] in
theorem lower_control (h : Control f x) (pos : 0 < height x e)
    (lo : low (f e) ∈ cut x e a) (hi : high (f e) ∉ cut x e a) (p : V → ℤ) :
    Control f (lower f x e a p) := by
  have he : crosses (cut x e a) (f e) := by simp [cross_axis,lo,hi]
  constructor
  · intro i
    by_cases eq : i = e
    · subst i
      simp [lower,point,charge,bill,he]
      unfold height charge at pos
      omega
    simpa [lower,point,charge,eq] using h.diag i
  · intro i
    by_cases eq : i = e
    · subst i
      have g := h.gap e
      unfold level charge at g
      simp [lower,point,charge,level,bill,he,flag,lo,hi]
      omega
    simpa [lower,point,charge,level,eq] using h.gap i
  intro i j ne
  by_cases eq : i = e
  · subst i
    have d := sub_le_sub (h.other e j ne)
      (le_refl (if crosses (cut x e a) (f j) then (1:ℤ) else 0))
    rw [← gradient] at d
    simpa [lower,point,charge,level,bill,ne.symm] using d
  simpa [lower,point,charge,level,eq] using h.other i j ne

end GroupOptimization.GeneralDeltaIP.Flow.Cone.Tariff
