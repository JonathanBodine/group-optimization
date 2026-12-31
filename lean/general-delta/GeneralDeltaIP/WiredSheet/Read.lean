import GeneralDeltaChallenges.GroundModel
import GeneralDeltaIP.GroundAnchors.Results

/-!
# Separating the two parts of a nonnegative reading vector

Each edge with two nonfixed endpoints lies outside the regular
coordinates. The margin on its reading is the strict height increment
between the corresponding literals.
-/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Gain.Wiring

open Finset Matrix Module Cap
open scoped Classical

variable {V : Type} {N h d A l : ℕ} {D : Wiring V N}
  {B : Finset (Fin N)} {T : Matrix (Fin h) (Fin N) ℤ} {p : V → ℝ} {x : Fin N → ℝ}

theorem Core.zero (h : D.Core B) (p : V → ℝ) {i} (hi : i ∈ B) : D.read p i = 0 := by
  rw [read,(h i hi).1,(h i hi).2,sub_self]

theorem Core.outside (h : D.Core B) {i v w} (step : D.Goes i v w) (nv : D.rev v ≠ v) :
    i ∉ B := by
  intro hi
  rcases step with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact nv (by rw [(h i hi).1,D.fixed])
  exact nv (by rw [(h i hi).2,D.fixed,D.fixed])

theorem Represents.parts (rep : D.Represents T B) (ker : realMatrix T *ᵥ x = 0)
    (nonneg : ∀ i, 0 ≤ x i) :
    ∃ u p, Cone T B u ∧ D.Odd p ∧ x = u + D.read p ∧
      (∀ i, u i ≤ x i) ∧ (∀ i, 0 ≤ D.read p i ∧ D.read p i ≤ x i) := by
  obtain ⟨u,p,supp,ut,odd,eq⟩ := (rep.2.2 x).mp ker
  have parts (i) : (u i = 0 ∧ D.read p i = x i) ∨ (u i = x i ∧ D.read p i = 0) := by
    by_cases hi : i ∈ B
    · exact Or.inr ⟨by rw [eq, Pi.add_apply,rep.1.zero p hi,add_zero],rep.1.zero p hi⟩
    exact Or.inl ⟨supp i hi,by rw [eq, Pi.add_apply,supp i hi,zero_add]⟩
  exact ⟨u,p,⟨supp,fun i ↦ by rcases parts i with h|h <;> rw [h.1]; simp [nonneg i],ut⟩,
    odd,eq,fun i ↦ by rcases parts i with h|h <;> rw [h.1]; simp [nonneg i],
    fun i ↦ by rcases parts i with h|h <;> rw [h.2] <;> simp [nonneg i]⟩

theorem increment (core : D.Core B) {u : Fin N → ℝ} (supp : On B u)
    (odd : D.Odd p) (eq : x = u + D.read p)
    {s : ℝ} (margin : ∀ i, s ≤ x i) {v w} (arc : D.Arc v w) :
    p v + s ≤ p w := by
  obtain ⟨nv,_,i,e⟩ := arc
  have bound := margin i
  rw [eq,Pi.add_apply,supp i (core.outside e nv),zero_add,e.read odd] at bound
  linarith

theorem allowed (odd : D.Odd p) (nn : ∀ i, 0 ≤ D.read p i) {v} (pos : 0 < p v) :
    ¬ D.Blocked v := by
  rintro (fix|⟨i,w,edge,fix⟩)
  · exact pos.ne' (odd.zero fix)
  have := nn i
  rw [edge.read odd,odd.zero fix] at this
  linarith

theorem bounded (path : D.Grounded A) (odd : D.Odd p)
    (box : ∀ i, 0 ≤ D.read p i ∧ D.read p i ≤ 1) (v) : |p v| ≤ (A : ℝ) + 1 := by
  obtain ⟨_,_,est⟩ := groundAnchors D path v
  have h := est p odd 1 zero_le_one fun i _ ↦ by
    rw [abs_of_nonneg (box i).1]
    exact (box i).2
  linarith

end GroupOptimization.GeneralDeltaIP.Gain.Wiring
