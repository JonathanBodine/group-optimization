import TrimodularIP.SearchCode.Projection

/-!
# Integer displays and explicit numerator-denominator pairs

Paper II's label solver uses numerators and denominators separately.
The distance LP for an integral display and a grid point can supply them
without requiring a denominator-extraction instruction.
-/

noncomputable section
namespace GroupOptimization.TrimodularIP.Margin

open Matrix Polyhedra IP GroupSFM.Machine GroupConstrainedIP.Certificates

def Whole (x : ℚ) : Prop := ∃ a : ℤ, x = a

namespace Whole
theorem zero : Whole 0 := ⟨0,by simp⟩
theorem one : Whole 1 := ⟨1,by simp⟩
theorem neg {x} (hx : Whole x) : Whole (-x) := by
  obtain ⟨a,rfl⟩ := hx
  exact ⟨-a,by simp⟩

theorem mul {x y} (hx : Whole x) (hy : Whole y) : Whole (x*y) := by
  obtain ⟨a,rfl⟩ := hx
  obtain ⟨b,rfl⟩ := hy
  exact ⟨a*b,by simp⟩

theorem ofNat (a : ℕ) : Whole a := ⟨a,by simp⟩

variable {m n : ℕ}

theorem cons {x : ℚ} {y : Query n} (hx : Whole x) (hy : ∀ i, Whole (y i))
    (i : Fin (n+1)) : Whole (Fin.cons (α := fun _ ↦ ℚ) x y i) := by
  cases i using Fin.cases
  · exact hx
  · rename_i i
    simpa using hy i

theorem append {x : Query m} {y : Query n} (hx : ∀ i, Whole (x i)) (hy : ∀ i, Whole (y i))
    (i : Fin (m+n)) : Whole (Fin.append x y i) := by
  cases i using Fin.addCases <;> simp [hx,hy]

theorem single {a : ℚ} (h : Whole a) (j i : Fin n) : Whole ((Pi.single j a : Query n) i) := by
  by_cases e : i = j
  · simpa [e] using h
  simpa [e] using zero

theorem matrix {A : Mat ℚ m n} (h : ∀ i j, Whole (A i j)) :
    ∃ M : Mat ℤ m n, A = overQ M := by
  unfold Whole at h
  choose M h using h
  exact ⟨Matrix.of M,Matrix.ext h⟩

theorem fractions {v : Query n} {d : ℕ} (hd : 0 < d) (h : ∀ i, Whole (v i * d)) :
    ∃ y : Fractions n, y.val = v ∧ ∀ i, y.den i = d := by
  unfold Whole at h
  choose f hf using h
  refine ⟨⟨f,fun _ ↦ d,fun _ ↦ hd⟩,funext fun i ↦ ?_,fun _ ↦ rfl⟩
  exact (div_eq_iff (by positivity : (d : ℚ) ≠ 0)).mpr (hf i).symm

end Whole

namespace Shadow

variable {k : ℕ} (P : Shadow k)

def Integral : Prop := (∀ i j, Whole (P.A i j)) ∧ ∀ i, Whole (P.b i)

theorem dist_matrix (h : P.Integral) : ∃ M, P.distA = overQ M := by
  apply Whole.matrix
  intro i j
  cases i using Fin.addCases with
  | left i =>
    simp only [distA,Matrix.of_apply,Fin.append_left]
    exact Whole.cons .zero (h.1 i) j
  | right i =>
    cases i using Fin.addCases <;>
      simp only [distA,Matrix.of_apply,Fin.append_left,Fin.append_right]
    · exact Whole.cons (.neg .one) (Whole.single .one _) j
    · exact Whole.cons (.neg .one) (Whole.single (.neg .one) _) j

theorem dist_rhs (h : P.Integral) (hk : 0 < k) {y : Query k} (hy : OnGrid y) :
    ∃ b : Fractions (P.m + (k+k)), b.val = P.distB y ∧ ∀ i, b.den i = mesh k := by
  have hp := mesh_pos hk
  have g (i : Fin k) : Whole (y i * mesh k) := by
    obtain ⟨a,_,he⟩ := hy i
    rw [he, div_mul_cancel₀ _ (by positivity)]
    exact Whole.ofNat _
  apply Whole.fractions hp
  intro i
  cases i using Fin.addCases with
  | left i =>
    simp only [distB,Fin.append_left]
    exact (h.2 i).mul (Whole.ofNat _)
  | right i =>
    cases i using Fin.addCases <;>
      simp only [distB,Fin.append_left,Fin.append_right,Pi.neg_apply,neg_mul]
    · exact g _
    · exact (g _).neg

theorem dist_cost :
    ∃ c : Fractions (P.n+1), c.val = P.distC ∧ ∀ i, c.den i = 1 := by
  apply Whole.fractions (d := 1) (by decide)
  intro i
  simp only [Nat.cast_one,mul_one]
  exact Whole.cons (.neg .one) (y := (0 : Query P.n)) (fun _ ↦ .zero) i

end Shadow

namespace Code

variable {Ω : Type*} {E : Env Ω} {m n k : Ω → ℕ}

theorem fractionsCode {v : ∀ u, Fractions (n u)} {x : ∀ u, Query (n u)} {d : Ω → ℕ}
    (hx : SP E (fun u ↦ .rats (x u))) (hd : SP E (fun u ↦ .rat (d u)))
    (hv : ∀ u, (v u).val = x u) (he : ∀ u i, (v u).den i = d u) :
    SP E (fun u ↦ .fractions (v u)) := by
  refine Run.both (P := fun _ _ ↦ True) (Q := fun _ _ ↦ True) ?_ ?_
  · refine hx.len.vector fun D l hi ↦ ?_
    refine (((hx.pull l).entry hi).mulQ (hd.pull l)).congr fun i ↦ ?_
    rw [← hv,← he i.1 i.2,Fractions.val]
    have := (v i.1).pos i.2
    rw [div_mul_cancel₀ _ (by positivity)]
  refine hx.len.vector fun D l _ ↦ ?_
  exact (hd.pull l).congr fun i ↦ by rw [he]

theorem integralMatrixCode {A : ∀ u, Mat ℚ (m u) (n u)} {M : ∀ u, Mat ℤ (m u) (n u)}
    (h : SP E (fun u ↦ .mat (A u))) (e : ∀ u, A u = overQ (M u)) :
    SP E (fun u ↦ .integerMatrix (M u)) :=
  h.congr fun u ↦ by rw [e]; rfl

end Code
end GroupOptimization.TrimodularIP.Margin
