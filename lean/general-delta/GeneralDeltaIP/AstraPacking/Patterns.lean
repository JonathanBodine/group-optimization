import GeneralDeltaIP.AstraPacking.Majority
import GeneralDeltaIP.AstraPacking.Radius
import GeneralDeltaIP.AstraPacking.PairPaths

/-! # Labels on the three pairs at one private center -/

noncomputable section
namespace GroupOptimization.GeneralDeltaIP.AstraPacking.Word.Patterns
open Finset Packing Strips
open scoped Classical

variable {V G R I : Type} [AddCommGroup G] [Fintype R] [DecidableEq R] [DecidableEq V]
  [Fintype I] {A B : Finset R} {U : Finset (Finset R)} {a : R → G} {P : Page G}
  {t : Transfer}

def center (x : R → Fin 3 → ℤ) := univ.filter fun i ↦ middle (x i) = 1

def terminal (x : R → Fin 3 → ℤ) (j : Fin 3) := univ.filter fun i ↦ x i j = 1

def trace (x : R → Fin 3 → ℤ) (U : Finset (Finset R)) (j : Fin 3) :=
  (bit U (terminal x j) - bit U (center x)) • axis j

variable {x : R → Fin 3 → ℤ} {j : Fin 3}

theorem center_bit (bits : ∀ i j, x i j = 0 ∨ x i j = 1) (i) :
    bit (test i) (center x) = middle (x i) := by
  rcases mid_bit (bits i) with h|h <;> simp [bit,center,h]

theorem end_bit (bits : ∀ i j, x i j = 0 ∨ x i j = 1) (i j) :
    bit (test i) (terminal x j) = x i j := by
  rcases bits i j with h|h <;> simp [bit,terminal,h]

theorem pos_axis (bits : ∀ i j, x i j = 0 ∨ x i j = 1)
    {i} (hi : i ∈ terminal x j) (miss : i ∉ center x) :
    Corner.delta (x i) = axis j := by
  have hj := (mem_filter.mp hi).2
  have lo : middle (x i) = 0 := (mid_bit (bits i)).resolve_right
    (fun h ↦ miss (mem_filter.mpr ⟨mem_univ _,h⟩))
  rw [read (j := j) (bits i) (by omega),hj,lo,sub_zero,one_smul]

theorem neg_axis (bits : ∀ i j, x i j = 0 ∨ x i j = 1)
    {i} (hi : i ∈ center x) (miss : i ∉ terminal x j) :
    Corner.delta (x i) = -axis j := by
  have hj := (mem_filter.mp hi).2
  have lo : x i j = 0 := (bits i j).resolve_right
    (fun h ↦ miss (mem_filter.mpr ⟨mem_univ _,h⟩))
  rw [read (j := j) (bits i) (by omega),hj,lo,zero_sub,neg_one_smul]

theorem patterns (bits : ∀ i j, x i j = 0 ∨ x i j = 1)
    (ok : ∀ i, P.allow (Corner.delta (x i)) (a i)) :
    ∃ f : Fin 3 → Finset R → G,
      (∀ i, (∑ j, value (f j) (test i)) = a i) ∧
      (∀ U, Up U → ∀ j, P.allow (trace x U j) (value (f j) U)) := by
  have tiny (j : Fin 3) : Tiny (axis j) := by
    intro k
    fin_cases j <;> fin_cases k <;> decide
  choose f hf pay using fun j ↦ pair (center x) (terminal x j) a P (tiny j)
    (fun i hi miss ↦ by rw [← pos_axis bits hi miss]; exact ok i)
    (fun i hi miss ↦ by rw [← neg_axis bits hi miss]; exact ok i)
  refine ⟨f,?_,fun U up j ↦ pay j U up⟩
  intro i
  simp_rw [fun j ↦ hf j i,end_bit bits,center_bit bits]
  exact add_up (bits i) (ok i)

end GroupOptimization.GeneralDeltaIP.AstraPacking.Word.Patterns
