import TrimodularIP.Algorithm.FixAll

/-!
# A checked optimizer trial, Theorem 3.6 Steps 1 to 4
-/

noncomputable section

namespace GroupOptimization.TrimodularIP.UnitBox

open Matrix Circuits Finset
open scoped Classical

variable {ι : Type} [Fintype ι] {n : ℕ} {X : UnitBox ι n}
  {ℓ : Fin n → ℤ} {t : ℤ} {T : ℕ}

variable {test : UnitBox ι n → ℤ → ℕ → Bool} {R : ℕ} {Y : UnitBox ι n}

/-- A candidate from the row basis solving the homogeneous slack system.
The arbitrary value in the rank deficient branch is unreachable. -/
def solveBits (Y : UnitBox ι n) : Fin n → ℚ :=
  if h : Full Y.Q then
    let f := (recovery_basis h).choose
    let C := (recovery_basis h).choose_spec.choose
    Y.recover f C 0
  else 0

theorem solveBits_spec (h : Full Y.Q) (hy : ∀ i, i ∈ Y.fixed)
    {x} (hx : Y.Feasible x) : Margin.toReal Y.solveBits = x := by
  unfold solveBits
  rw [dite_eq_left h]
  apply (recovery_basis h).choose_spec.choose_spec.2
  ext i
  rw [hx.2 i (hy i)]
  simp [Margin.toReal]

/-- The direct checks on the recovered point include consistency of the
full linear system, integrality, feasibility in the input, and the target. -/
def checkBits (X Y : UnitBox ι n) (ℓ : Fin n → ℤ) (t : ℤ) : Option (Fin n → ℤ) :=
  let u := Margin.toReal Y.solveBits
  let x := uncast u
  if Y.slack u = 0 ∧ realVec x = u ∧ X.Qualifies ℓ t x then some x else none

theorem checkBits_sound {x} (h : X.checkBits Y ℓ t = some x) :
    X.Qualifies ℓ t x := by
  unfold checkBits at h
  dsimp only at h
  split at h
  · rename_i he
    rw [← Option.some.inj h]
    exact he.2.2
  contradiction

theorem checkBits_complete (h : Fixing ℓ t T X Y) (hy : ∀ i, i ∈ Y.fixed)
    {x} (hx : Y.Qualifies ℓ t x) : X.checkBits Y ℓ t = some x := by
  unfold checkBits
  dsimp only
  rw [solveBits_spec h.valid.full hy hx.1,uncast_real]
  exact ite_eq_left ⟨funext fun i ↦ hx.1.2 i (hy i),rfl,h.back x hx⟩

/-- Outer `none` requests a restart. Inner `none` reports infeasibility. -/
def trial (test : UnitBox ι n → ℤ → ℕ → Bool) (ℓ : Fin n → ℤ) (X : UnitBox ι n)
    (T : ℕ) : Option (Option (Fin n → ℤ)) :=
  if test X (-(X.objectiveBound ℓ:ℤ)) T then
    let t := X.trialValue ℓ (test X · T)
    let Y := fixAll test t T X
    (X.checkBits Y ℓ t).map some
  else some none

theorem trial_sound (h : X.Admissible) (hq : GoodTest ℓ test)
    {o} (ho : trial test ℓ X T = some o) : X.Optimum ℓ o := by
  unfold trial at ho
  split at ho
  · rename_i hyes
    obtain ⟨_,hb⟩ := trialValue_spec (q := (test X · T)) (ℓ := ℓ) h.full
      (fun z ↦ (hq X h z T).1) hyes
    obtain ⟨x,hx,rfl⟩ := Option.map_eq_some_iff.mp ho
    have he := checkBits_sound hx
    exact ⟨he.1,fun y hy ↦ (hb y hy).trans he.2⟩
  · rename_i hno
    obtain rfl := Option.some.inj ho
    intro x hx
    exact hno ((hq _ h _ T).1 ⟨x,hx,(abs_le.mp (objective_bound_int h.full hx ℓ)).1⟩)

theorem trial_complete (h : X.Admissible) (hq : GoodTest ℓ test)
    (hr : WeightBoundAt R) (ht : R ≤ T ∨ Nat.card ι ≤ T) :
    ∃ o, trial test ℓ X T = some o := by
  unfold trial
  split
  · rename_i hyes
    obtain ⟨ha,_⟩ := trialValue_spec (q := (test X · T)) (ℓ := ℓ) h.full
      (fun z ↦ (hq X h z T).1) hyes
    let t := X.trialValue ℓ (test X · T)
    obtain ⟨he,hf⟩ := fixAll_spec (t := t) (T := T) h hq
    obtain ⟨x,hx⟩ := he.exactTrial R hr ht ((hq X h t T).2 R hr ht ha)
    exact ⟨some x,by dsimp only; rw [checkBits_complete he hf hx]; rfl⟩
  · exact ⟨none,rfl⟩

end GroupOptimization.TrimodularIP.UnitBox
