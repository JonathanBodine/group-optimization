import GeneralDeltaIP.AstraPacking.Patterns
import GeneralDeltaIP.AstraPacking.TripleRequests

/-! # Every separated family of clips satisfies the request at each triple -/

noncomputable section
namespace GroupOptimization.GeneralDeltaIP.AstraPacking.Word.Patterns
open Finset Packing Strips
open scoped Classical

variable {V G R I : Type} [AddCommGroup G] [Fintype R] [DecidableEq R] [DecidableEq V]
  [Fintype I] {A B : Finset R} {U : Finset (Finset R)} {a : R → G} {P : Page G}
  {t : Transfer}

variable {w u : R → ℝ} {L q : ℕ} {x : R → Fin 3 → ℤ} {f : Fin 3 → Finset R → G}

def Small (P : Page G) (x : R → Fin 3 → ℤ) (w : R → ℝ) (L : ℕ) : Prop :=
  (∑ i, if Corner.delta (x i) ∈ P.high then 0 else w i) ≤ (L : ℝ)

theorem localize (bits : ∀ i j, x i j = 0 ∨ x i j = 1)
    (nn : ∀ i, 0 ≤ w i) (weights : Adjusted w u) (small : Small P x w L)
    {α β : ℝ} (clip : Clip (height u) α β U) (j) (off : trace x U j ∉ P.high) :
    α-L ≤ height u (center x) ∧ height u (center x) ≤ β+L := by
  apply radius clip nn weights _ _ off
  · intro low
    refine (sum_le_sum ?_).trans small
    intro i _
    split
    · rename_i h
      simp [pos_axis bits h.1 h.2,low]
    split <;> simp [nn i]
  · intro low
    refine (sum_le_sum ?_).trans small
    intro i _
    split
    · rename_i h
      simp [neg_axis bits h.1 h.2,low]
    split <;> simp [nn i]

theorem together (bits : ∀ i j, x i j = 0 ∨ x i j = 1)
    (nn : ∀ i, 0 ≤ w i) (weights : Adjusted w u) (small : Small P x w L)
    (ok : ∀ U, Up U → ∀ j, P.allow (trace x U j) (value (f j) U))
    {E : Type} [Fintype E] (size : Fintype.card E ≤ q)
    (α β : E → ℝ) (Y : E → Finset (Finset R))
    (clip : ∀ i, Clip (height u) (α i) (β i) (Y i))
    (sep : Separate α β L) :
    P.Request (3*q) (Corner.delta (∑ i, fun j ↦ bit (Y i) (terminal x j)))
      (∑ i, ∑ j, value (f j) (Y i)) := by
  refine tripleRequests P size _ (fun i ↦ bit (Y i) (center x))
    (fun i j ↦ value (f j) (Y i)) (fun _ _ ↦ binary _ _) (fun _ ↦ binary _ _)
    (fun i ↦ ok _ (clip i).up) ?_
  intro i k ne h j
  obtain ⟨r,hr⟩ := h
  by_contra hs
  have d := localize bits nn weights small (clip i) r hr
  have e := localize bits nn weights small (clip k) j hs
  rcases sep ne with h|h <;> linarith

end GroupOptimization.GeneralDeltaIP.AstraPacking.Word.Patterns
