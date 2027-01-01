import GeneralDeltaIP.AstraPacking.Path

/-! # Two monotone paths encode a pair with labels in either direction -/

noncomputable section
namespace GroupOptimization.GeneralDeltaIP.AstraPacking.Word.Patterns
open Finset Packing Strips
open scoped Classical

variable {V G R I : Type} [AddCommGroup G] [Fintype R] [DecidableEq R] [DecidableEq V]
  [Fintype I] {A B : Finset R} {U : Finset (Finset R)} {a : R → G} {P : Page G}
  {t : Transfer}

omit [Fintype R] in
theorem diff_bit (U : Finset (Finset R)) (A B : Finset R) :
    bit U B - bit U A = 0 ∨ bit U B - bit U A = 1 ∨ bit U B - bit U A = -1 := by
  have := binary U A
  have := binary U B
  omega

theorem path_allow {f : Finset R → G} (p : Path A B a f) (le : A ⊆ B)
    (ok : ∀ i ∈ B, i ∉ A → P.allow t (a i)) (up : Up U) :
    P.allow ((bit U B - bit U A) • t) (value f U) := by
  by_cases b : B ∈ U
  · by_cases h : A ∈ U
    · rw [p.still U up (fun _ ↦ h)]
      simpa [bit,h,b] using P.zero
    obtain ⟨i,hi,off,eq⟩ := p.rises U up b h
    rw [eq]
    simpa [bit,b,h] using ok i hi off
  have h : A ∉ U := fun h ↦ b (up _ h _ le)
  rw [p.still U up (fun m ↦ (b m).elim)]
  simpa [bit,h,b] using P.zero

theorem pair (A B : Finset R) (a : R → G) (P : Page G) (tiny : Tiny t)
    (pos : ∀ i ∈ B, i ∉ A → P.allow t (a i))
    (neg : ∀ i ∈ A, i ∉ B → P.allow (-t) (a i)) :
    ∃ f : Finset R → G, (∀ i, value f (test i) =
      if bit (test i) B ≠ bit (test i) A then a i else 0) ∧
      ∀ U, Up U → P.allow ((bit U B - bit U A) • t) (value f U) := by
  let Z := A ∩ B
  obtain ⟨x,hx⟩ := path (show Z ⊆ B from inter_subset_right) a
  obtain ⟨y,hy⟩ := path (show Z ⊆ A from inter_subset_left) a
  refine ⟨x+y,?_,?_⟩
  · intro i
    have eq : value (x+y) (test i) = value x (test i) + value y (test i) := by
      simp [value,sum_add_distrib]
    rw [eq,hx.basis,hy.basis]
    by_cases h : i ∈ A <;> by_cases k : i ∈ B <;> simp [bit,h,k,Z]
  intro U up
  have h := path_allow hx inter_subset_right (P := P) (t := t)
    (fun i hi no ↦ pos i hi (fun h ↦ no (mem_inter.mpr ⟨h,hi⟩))) up
  have k := path_allow hy inter_subset_left (P := P) (t := -t)
    (fun i hi no ↦ neg i hi (fun h ↦ no (mem_inter.mpr ⟨hi,h⟩))) up
  have eq : (bit U B - bit U Z) • t + (bit U A - bit U Z) • (-t) =
      (bit U B - bit U A) • t := by
    rw [smul_neg,← sub_eq_add_neg,← sub_smul,sub_sub_sub_cancel_right]
  have good : Tiny ((bit U B - bit U A) • t) := by
    rcases diff_bit U A B with e|e|e
    · simp [e,Tiny]
    · simpa [e] using tiny
    · intro j
      simpa [e] using tiny j
  have out := P.add _ _ _ _ h k (by rw [eq];exact good)
  rw [eq] at out
  simpa [value,sum_add_distrib] using out

end GroupOptimization.GeneralDeltaIP.AstraPacking.Word.Patterns
