import TrimodularIP.Program

/-! # Initialization and the zero-target test with an empty cost vector -/

namespace GroupOptimization.TrimodularIP.Label

open GroupConstrainedIP.Certificates GroupSFM GroupSFM.Machine

variable {Ω : Type*} {E : Env Ω} {K : Ω → ℕ} {t : Ω → ℤ}

/-- Count a positive index to recover the discrete unit. Division of a
nonzero target by itself then supplies the rational unit. -/
theorem seedOfTarget (hk : Act E (fun i ↦ .idx (K i))) (ht : Act E (fun i ↦ .rat (t i)))
    (hp : ∀ i, 0 < K i) (hn : ∀ i, t i ≠ 0) : Act E (fun _ ↦ Seed.seed true) := by
  have unit : Act E (fun _ ↦ .idx 1) := by
    obtain ⟨_,h⟩ := hk.pair hk
    let x := fun i ↦ Value.pair (.idx (K i)) (.idx (K i))
    have step (i) : Seed.Short silent (x i).words (x i).width (x i) Seed.left (.idx (K i)) 5 := by
      apply Seed.Short.mono (i := 1) _ (by decide)
      apply Seed.Short.prim rfl <;> simp [x,Value.words,Value.width]
      omega
    choose c he hw hb _ using fun i ↦ Seed.countUnit_short (step i) (hp i)
      (by simp [x,Value.words]; omega) le_rfl le_rfl
    refine ⟨_,h.comp (q := .rational (Seed.countUnit Seed.left))
      ⟨c,fun i ↦ .rational (he i),?_,h.out.2.mono hb⟩⟩
    exact ((((Small.const 3).mul h.out.1).add (.const 22)).mul
      ((((Small.const 8).mul h.out.1).add (.const 80)).pow 2)).mono hw
  have q : Act E (fun _ ↦ .rat 1) :=
    (ht.pair ht).reg .divQ .divQ (fun i ↦ by simp [WithLiterals.Prim.eval,hn i])
      (fun i ↦ by simp [Prim.eval,hn i])
  exact unit.pair q

/-- Subtraction and two weak comparisons test the target before seeding. -/
theorem zeroTargetTest (ht : Act E (fun i ↦ .rat (t i))) :
    Act E (fun i ↦ .bit (decide (t i = 0))) := by
  have z : Act E (fun _ ↦ .rat 0) :=
    (ht.pair ht).reg .subQ .subQ (fun _ ↦ by simp [WithLiterals.Prim.eval])
      (fun _ ↦ by simp [Prim.eval])
  have lo : Act E (fun i ↦ .bit (decide ((t i : ℚ) ≤ 0))) :=
    (ht.pair z).reg .leQ .leQ (fun _ ↦ rfl) (fun _ ↦ rfl)
  have hi : Act E (fun i ↦ .bit (decide (0 ≤ (t i : ℚ)))) :=
    (z.pair ht).reg .leQ .leQ (fun _ ↦ rfl) (fun _ ↦ rfl)
  have he (i) : (decide (t i ≤ 0) && decide (0 ≤ t i)) = decide (t i = 0) := by
    rcases lt_trichotomy (t i) 0 with h|h|h
    · simp [h.not_ge,h.ne]
    · simp [h]
    · simp [h.not_ge,h.ne']
  exact (lo.pair hi).reg .and .and
    (fun i ↦ by simp [WithLiterals.Prim.eval,he i])
    (fun i ↦ by simp [Prim.eval,he i])

end GroupOptimization.TrimodularIP.Label
