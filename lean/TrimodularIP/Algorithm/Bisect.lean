import TrimodularIP.Algorithm.Objective

/-!
# Bisection with provisional answers, Theorem 3.6 Steps 1 and 2
-/

noncomputable section

namespace GroupOptimization.TrimodularIP.UnitBox

open Matrix Circuits Finset
open scoped Classical

variable {ι : Type} [Fintype ι] {n : ℕ} {X : UnitBox ι n}
  {ℓ : Fin n → ℤ} {t : ℤ} {T : ℕ}

/-- No monotonicity or finiteness hypothesis on the answers. -/
def bisect (q : ℤ → Bool) : ℕ → ℤ → ℤ → ℤ
  | 0, a, _ => a
  | k + 1, a, b =>
    if b ≤ a + 1 then a
    else
      let m := (a+b) / 2
      if q m then bisect q k m b else bisect q k a m

theorem bisect_spec {q : ℤ → Bool} {P : ℤ → Prop} (hq : ∀ z, P z → q z = true)
    {k : ℕ} {a b : ℤ} (ha : q a = true) (hb : ¬ P b) (hab : a < b)
    (hw : b - a ≤ 2^k) :
    q (bisect q k a b) = true ∧ ¬ P (bisect q k a b + 1) := by
  induction k generalizing a b with
  | zero =>
    rw [pow_zero] at hw
    rw [bisect,show a+1=b by omega]
    exact ⟨ha,hb⟩
  | succ k ih =>
    rw [pow_succ] at hw
    rw [bisect]
    split
    · rw [show a+1=b by omega]; exact ⟨ha,hb⟩
    · dsimp only
      split
      · rename_i hm
        exact ih hm hb (by omega) (by omega)
      · rename_i hm
        exact ih ha (fun h ↦ hm (hq _ h)) (by omega) (by omega)

def GoodTest (ℓ : Fin n → ℤ) (test : UnitBox ι n → ℤ → ℕ → Bool) : Prop :=
  ∀ Y, Admissible Y → ∀ s U, Y.TrialAnswer ℓ s U (test Y s U)

theorem goodTest_exists (ℓ : Fin n → ℤ) :
    ∃ test : UnitBox ι n → ℤ → ℕ → Bool, GoodTest ℓ test := by
  refine ⟨fun Y s U ↦ if h : Admissible Y then
    (thresholdTest h.full h.minors ℓ s U).choose else false,?_⟩
  intro Y h s U
  dsimp only
  rw [dite_eq_left h]
  exact (thresholdTest h.full h.minors ℓ s U).choose_spec

def trialValue (X : UnitBox ι n) (ℓ : Fin n → ℤ) (q : ℤ → Bool) : ℤ :=
  let B := X.objectiveBound ℓ
  bisect q (2*B+1).size (-(B:ℤ)) ((B:ℤ)+1)

theorem trialValue_spec (hf : Full X.Q) {q : ℤ → Bool}
    (hq : ∀ z, (∃ x, X.Qualifies ℓ z x) → q z = true)
    (hl : q (-(X.objectiveBound ℓ : ℤ)) = true) :
    q (X.trialValue ℓ q) = true ∧
      ∀ x : Fin n → ℤ, X.Feasible (realVec x) → ℓ ⬝ᵥ x ≤ X.trialValue ℓ q := by
  let B := X.objectiveBound ℓ
  have hu : ¬ ∃ x, X.Qualifies ℓ ((B:ℤ)+1) x := by
    rintro ⟨x,hx,hc⟩
    have he : (B:ℤ)+1 ≤ B := hc.trans (abs_le.mp (objective_bound_int hf hx ℓ)).2
    omega
  have hw : (B:ℤ)+1 - (-(B:ℤ)) ≤ 2^(2*B+1).size := by
    have he : 2*B+1 < 2^(2*B+1).size :=
      lt_of_not_ge (fun h ↦ (lt_irrefl _) (Nat.lt_size.mpr h))
    rw [show (B:ℤ)+1 - (-(B:ℤ)) = ((2*B+1:ℕ):ℤ) by omega]
    exact_mod_cast he.le
  obtain ⟨hy,hno⟩ := bisect_spec hq hl hu (by dsimp [B]; omega) hw
  refine ⟨hy,fun x hx ↦ le_of_not_gt fun h ↦ ?_⟩
  exact hno ⟨x,hx,Int.add_one_le_of_lt h⟩

end GroupOptimization.TrimodularIP.UnitBox
