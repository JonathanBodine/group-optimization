import TrimodularIP.Linkage.Tests

/-! # Joint columns with the improving direction -/

set_option autoImplicit false
noncomputable section

namespace GroupOptimization.TrimodularIP.Linkage

open Circuits Representatives Sites Sites.Projection Matrix Finset Function
open scoped Classical

variable {ι κ τ : Type} [Fintype ι] {n : ℕ} {D : Matrix ι (Fin n) ℤ}
  {F : Matrix κ (Fin n) ℝ} {γ r : Fin n → ℤ} {I J S T : Finset ι}
  {x y z d : Fin n → ℝ} {i j a b : ι} {P c : Form n}

variable {p : τ → ι} {u : τ → Fin n → ℝ} {B : Set ι} {w : B → Fin n → ℝ}
  {s t : τ} {K : Finset τ}

def attachDir (d : Fin n → ℝ) (u : τ → Fin n → ℝ) : Option τ → Fin n → ℝ
  | none => d
  | some k => u k

def replaceLift (d : Fin n → ℝ) (u : τ → Fin n → ℝ) (s : τ) (t : τ) :=
  if s = t then u t - d else u t

omit [Fintype ι] in
theorem Edge.append (h : Edge D p u d) {v : τ → Fin n → ℝ} (e : ι) {z : Fin n → ℝ}
    (hs : z = d ∨ z = -d) (he : position D e z = 1) (hv : CommonZero D v e)
    (hu : ∀ t, v t = u t ∨ v t = u t - d) : Joint D (attachDir z v) := by
  have h1 (i) (hi : position D i d = 0) : position D i z = 0 := by
    rcases hs with h|h <;> simp [h,hi]
  have h2 (i) (hi : position D i d = 0) (j) : position D i (v j) = position D i (u j) := by
    rcases hu j with h|h <;> simp [h,hi]
  refine ⟨fun k ↦ k.elim e p,?_,?_⟩
  · rintro (_|j) (_|k)
    · exact he.trans (ite_eq_left rfl).symm
    · simpa [attachDir] using hv k
    · simpa [attachDir] using h1 _ (h.kernel j)
    · simp [attachDir,h2 _ (h.kernel j),h.unit j k]
  · intro y hz hp
    obtain ⟨t,rfl⟩ := h.line y (fun j ↦ hp (.some j)) fun i hi hd ↦ hz i fun
      | none => h1 i hd
      | some k => (h2 i hd k).trans (hi k)
    have hn : position D e d ≠ 0 := by
      intro h0
      exact one_ne_zero (he.symm.trans (h1 _ h0))
    have ht : position D e (t • d) = 0 := hp none
    rw [map_smul,smul_eq_mul] at ht
    rw [(mul_eq_zero.mp ht).resolve_right hn,zero_smul]

omit [Fintype ι] in
theorem Edge.joint (h : Edge D p u d) (hz : CommonZero D u i) (he : position D i d = -1) :
    Joint D (attachDir (-d) u) :=
  h.append i (.inr rfl) (by simp [he]) hz fun _ ↦ .inl rfl

omit [Fintype ι] in
theorem Edge.adjusted (h : Edge D p u d) (ht : Touches D u d s) :
    Joint D (attachDir d (replaceLift d u s)) := by
  obtain ⟨i,hi,he⟩ := ht
  apply h.append i (.inl rfl) he
  · intro t
    by_cases hs : s = t <;> simp [replaceLift,hs,he,hi _]
  intro t
  by_cases hs : s = t <;> simp [replaceLift,hs]

end GroupOptimization.TrimodularIP.Linkage
