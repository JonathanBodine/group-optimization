import GeneralDeltaIP.AstraPacking.Clips
import GeneralDeltaIP.AstraPacking.Sweep
import GeneralDeltaIP.AstraPacking.CornerBooks

/-! # Cographic central bags by the upset estimate

Take the poset of subsets of the packing index set. All original bits and
all intermediate menu bits are represented by their membership patterns.
A packed cut extends to the upset of patterns containing its index.
-/

noncomputable section
namespace GroupOptimization.GeneralDeltaIP.AstraPacking.Word.Patterns
open Finset Packing Strips
open scoped Classical

variable {V G R I : Type} [AddCommGroup G] [Fintype R] [DecidableEq R] [DecidableEq V]
  [Fintype I] {A B : Finset R} {U : Finset (Finset R)} {a : R → G} {P : Page G}
  {t : Transfer}

def pattern (X : R → Finset V) (v : V) := univ.filter (fun i ↦ v ∈ X i)

def total (f : I → Fin 3 → Finset R → G) : Finset R → G := ∑ i, ∑ j, f i j

omit [Fintype R] [DecidableEq R] in
theorem total_value (f : I → Fin 3 → Finset R → G) (U : Finset (Finset R)) :
    value (total f) U = ∑ i, ∑ j, value (f i j) U := by
  simp only [value,total,Finset.sum_apply]
  rw [sum_comm]
  exact sum_congr rfl (fun _ _ ↦ sum_comm)

theorem corners : CornerBooks := by
  intro q L
  obtain ⟨b,bound⟩ := strips q L
  refine ⟨b,?_⟩
  intro G V I _ _ _ _ _ card S H groups T c rule R _ X a w ok mark nn load
  let x (i : I) (r : R) := Corner.bits (c i) (X r)
  have bits (i r j) : x i r j = 0 ∨ x i r j = 1 := by
    unfold x Corner.bits
    split <;> simp
  have read (i j) : terminal (x i) j = pattern X (c i j) := by
    ext r
    simp [x,terminal,pattern,Corner.bits]
  choose f paid allow using fun i ↦ patterns (a := fun r ↦ a r i)
    (P := T i) (bits i) (fun r ↦ ok r i)
  refine bound card S H groups (total f) test w test_up ?_ nn ?_
  · intro r
    rw [total_value]
    simpa only [paid] using mark r
  intro u weights E _ size α β Y clip sep
  have req (i) := together (bits i) nn weights
    (show Small (T i) (x i) w L from load i) (allow i) size α β Y clip sep
  let p (v : V) := ∑ e, bit (Y e) (pattern X v)
  let g (i) := ∑ e, ∑ j, value (f i j) (Y e)
  have all (i) : (T i).Request (3*q) (Corner.delta (p ∘ c i)) (g i) := by
    have eq : p ∘ c i = ∑ e, fun j ↦ bit (Y e) (terminal (x i) j) := by
      ext j
      simp [p,Finset.sum_apply,read]
    rw [eq]
    exact req i
  simp_rw [total_value]
  rw [sum_comm]
  exact rule p g all

end GroupOptimization.GeneralDeltaIP.AstraPacking.Word.Patterns
