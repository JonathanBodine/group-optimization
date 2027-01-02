import TrimodularIP.Negative.Counts

/-!
# The finite packing LP in position coordinates

A variable for every nonnegative circuit suffices for the auxiliary LPs.
The transition back to arbitrary index sets will use an integral cover.
-/

noncomputable section

namespace GroupOptimization.TrimodularIP.Negative

open Circuits Matrix Sites Representatives Marked Finset Function
open scoped Classical

variable {ι κ τ : Type} [Fintype ι] {V : Submodule ℝ (ι → ℝ)}
  {a b q : ι → ℤ} {x : ι → ℝ} {c : (ι → ℝ) →ₗ[ℝ] ℝ}

def Dir (V : Submodule ℝ (ι → ℝ)) := {q : ι → ℤ // Circuit V q ∧ 0 ≤ q}

namespace Dir

def vec (q : Dir V) : ι → ℤ := q.val

theorem circ (q : Dir V) : Circuit V q.vec := q.property.1

theorem nn (q : Dir V) : 0 ≤ q.vec := q.property.2

theorem mem (q : Dir V) : realVec q.vec ∈ V := q.circ.elementary.mem

theorem pos (q : Dir V) : 0 ≤ realVec q.vec := cast_nn q.nn

theorem finite (hv : UnitSpace V) : Finite (Dir V) := by
  apply Finite.of_injective (fun q : Dir V ↦ support q.vec)
  intro u v he
  apply Subtype.ext
  change u.vec = v.vec
  ext i
  have hh : u.vec i ≠ 0 ↔ v.vec i ≠ 0 := Set.ext_iff.mp he i
  rcases Marked.binary hv u.circ u.nn i with hu|hu <;>
    rcases Marked.binary hv v.circ v.nn i with hv'|hv' <;> omega

theorem total_ge_one (q : Dir V) : 1 ≤ ∑ i, realVec q.vec i := by
  obtain ⟨i,hi⟩ := exists_coord q.circ.elementary.ne
  have hn : q.vec i ≠ 0 := by simpa using hi
  have h1 : 1 ≤ q.vec i := by have : 0 ≤ q.vec i := q.nn i; omega
  apply le_trans _ (single_le_sum (f := realVec q.vec) (fun j _ ↦ q.pos j) (mem_univ i))
  rw [realVec_apply]
  exact_mod_cast h1

end Dir

def live (a : ι → ℤ) (q : Dir V) : Prop := ¬ (3 : ℤ) ∣ a ⬝ᵥ q.vec

variable [Fintype (Dir V)] {w v : Dir V → ℝ}

def load (w : Dir V → ℝ) : ι → ℝ := ∑ q, w q • realVec q.vec

def loadMap (V : Submodule ℝ (ι → ℝ)) [Fintype (Dir V)] :
    (Dir V → ℝ) →ₗ[ℝ] (ι → ℝ) where
  toFun := load
  map_add' w v := by simp [load,add_smul,sum_add_distrib]
  map_smul' t w := by simp [load,smul_sum,mul_smul]

theorem load_mem (w : Dir V → ℝ) : load w ∈ V :=
  V.sum_mem fun q _ ↦ V.smul_mem _ q.mem

theorem load_le (h : v ≤ w) : load v ≤ load w :=
  sum_le_sum fun q _ ↦ smul_le_smul_of_nonneg_right (h q) q.pos

theorem load_nn (h : 0 ≤ w) : 0 ≤ load w :=
  sum_nonneg fun q _ ↦ smul_nonneg (h q) q.pos

theorem load_eval (c : (ι → ℝ) →ₗ[ℝ] ℝ) (w : Dir V → ℝ) :
    c (load w) = ∑ q, w q * c (realVec q.vec) := by
  simp [load, map_sum]

theorem load_dot (b : ι → ℝ) (w : Dir V → ℝ) :
    b ⬝ᵥ load w = ∑ q, w q * (b ⬝ᵥ realVec q.vec) := load_eval (row b) w

def cut (w : Dir V → ℝ) (p : Dir V → Prop) : Dir V → ℝ := fun q ↦ if p q then w q else 0

omit [Fintype (Dir V)] in
theorem cut_pos {p : Dir V → Prop} {q : Dir V} :
    0 < cut w p q ↔ 0 < w q ∧ p q := by
  unfold cut
  split <;> simp_all

structure Fits (x : ι → ℝ) (w : Dir V → ℝ) : Prop where
  nn : 0 ≤ w
  le : load w ≤ x

theorem Fits.cut (h : Fits x w) (p : Dir V → Prop) : Fits x (cut w p) := by
  constructor
  · intro q
    unfold Negative.cut
    split
    · exact h.nn q
    · exact le_rfl
  apply le_trans _ h.le
  apply load_le
  intro q
  unfold Negative.cut
  split
  · exact le_rfl
  · exact h.nn q

/-- A common capacity bound for a class of circuits. -/
def Cap (x : ι → ℝ) (p : Dir V → Prop) (B : ℝ) : Prop :=
  ∀ w, Fits x w → (∀ q, 0 < w q → p q) → ∑ q, w q ≤ B

variable {p p' : Dir V → Prop} {B C : ℝ}

theorem Cap.mono (h : Cap x p B) (hs : ∀ q, p' q → p q) : Cap x p' B :=
  fun w hw hp ↦ h w hw (fun q hq ↦ hs q (hp q hq))

theorem Cap.union (h : Cap x p B) (h' : Cap x p' C) : Cap x (fun q ↦ p q ∨ p' q) (B+C) := by
  intro w hw hp
  have h1 := h (cut w p) (hw.cut p) (fun _ hq ↦ (cut_pos.mp hq).2)
  have h2 := h' (cut w p') (hw.cut p') (fun _ hq ↦ (cut_pos.mp hq).2)
  apply le_trans _ (add_le_add h1 h2)
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro q _
  have hn : 0 ≤ w q := hw.nn q
  rcases hn.eq_or_lt with hz|hz
  · simp [cut,← hz]
  rcases hp q hz with hq|hq <;> simp [cut,hq] <;> split <;> positivity

/-- Three classes may overlap. No tie-breaking rule is needed. -/
theorem three (p : Dir V → Prop) (t : Fin 3 → Dir V → Prop)
    (h : ∀ i, Cap x (t i) B) (hs : ∀ q, p q → ∃ i, t i q) : Cap x p (3*B) := by
  rw [show 3*B = B+(B+B) by ring]
  apply ((h 0).union ((h 1).union (h 2))).mono
  intro q hq
  obtain ⟨i,hi⟩ := hs q hq
  fin_cases i <;> simp at hi <;> tauto

end GroupOptimization.TrimodularIP.Negative
