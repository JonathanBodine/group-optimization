import GeneralDeltaChallenges.FlowCone
import GeneralDeltaIP.OrderedBalance.Atoms

/-! # Linearity of balances and support-restricted edge relations -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Flow.Cone

open Finset Matrix
open scoped Classical

variable {V I : Type} [Fintype I] {f : I → Dart V} {z c x : I → ℤ}
  {e : I} {S X : Finset V}

theorem flux_apply (f : I → Dart V) (z : I → ℤ) (v : V) :
    flux f z v = ∑ i, z i * Values f i v := by
  simp [flux, Finset.sum_apply]

theorem flux_add (f : I → Dart V) (x y : I → ℤ) :
    flux f (x+y) = flux f x + flux f y := by
  simp [flux, add_smul, sum_add_distrib]

theorem flux_sub (f : I → Dart V) (x y : I → ℤ) :
    flux f (x-y) = flux f x - flux f y := by
  simp [flux, sub_smul, sum_sub_distrib]

theorem flux_smul (f : I → Dart V) (r : ℤ) (x : I → ℤ) :
    flux f (r • x) = r • flux f x := by
  simp [flux, mul_smul, Finset.smul_sum]

theorem dot_flux [Fintype V] (f : I → Dart V) (z : I → ℤ) (p : V → ℤ) :
    p ⬝ᵥ flux f z = ∑ i, z i * (p ⬝ᵥ Values f i) := by
  simp only [flux, dotProduct_sum, dotProduct_smul, smul_eq_mul]

theorem load_add (f : I → Dart V) (x y : I → ℤ) (S : Finset V) :
    load f (x + y) S = load f x S + load f y S := by
  unfold load
  rw [← sum_add_distrib]
  exact sum_congr rfl fun i _ ↦ by split <;> simp

theorem load_sub (f : I → Dart V) (x y : I → ℤ) (S : Finset V) :
    load f (x - y) S = load f x S - load f y S := by
  unfold load
  rw [← sum_sub_distrib]
  exact sum_congr rfl fun i _ ↦ by split <;> simp

theorem load_smul (f : I → Dart V) (r : ℤ) (x : I → ℤ) (S : Finset V) :
    load f (r • x) S = r * load f x S := by
  simp [load, Finset.mul_sum, mul_ite]

omit [Fintype I] in
theorem within.trans {y : I → ℤ} (h : within z x) (h' : within x y) : within z y :=
  fun i hi ↦ h' i (h i hi)

omit [Fintype I] in
theorem within.sub {y : I → ℤ} (h : within z x) (h' : within z y) : within z (x-y) :=
  fun i hi ↦ by simp [h i hi,h' i hi]

omit [Fintype I] in
theorem within.smul (h : within z x) (r : ℤ) : within z (r • x) :=
  fun i hi ↦ by simp [h i hi]

theorem same_mate (u : State V) : atom (mate u) = -atom u := by
  obtain ⟨v,b⟩ := u
  funext i
  cases b <;> by_cases h : i = v <;> simp [atom, mate, sgn,h]

theorem on_single (f : I → Dart V) (e : I) :
    flux f (fun i ↦ if i = e then 1 else 0) = Values f e := by
  simp [flux, ite_smul]

omit [Fintype I] in
theorem within_single (h : 0 < z e) : within z (fun i ↦ if i = e then 1 else 0) := by
  intro i hi
  simp [show i ≠ e from fun eq ↦ by subst i; omega]

end GroupOptimization.GeneralDeltaIP.Flow.Cone
