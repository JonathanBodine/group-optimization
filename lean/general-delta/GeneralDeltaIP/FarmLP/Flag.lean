import GeneralDeltaIP.BoxLP.Results

/-! # Recovering feasibility alongside the rounded LP solution -/

namespace GroupOptimization.GeneralDeltaIP.Terrain.Sorted

open Matrix GroupSFM GroupSFM.Machine GroupConstrainedIP Certificates
open TrimodularIP.Program TrimodularIP.Margin FiniteLP
open scoped Classical
open private divide from GeneralDeltaIP.BoxLP.Results

variable {Ω : Type} {src : Ω → Value} {m n : Ω → ℕ}
  {P : ∀ i, Problem (Fin (m i)) (Fin (n i))}

private theorem checkFlag {p : Ω → ℕ} {x : ∀ i, Fin (n i) → ℤ}
    (seed : Binary src (fun _ ↦ Seed.seed true))
    (arg : Binary src (fun i ↦ (P i).input))
    (reply : Binary src (fun i ↦ .pair (.rat (p i)) (.integerVector (x i))))
    (pos : ∀ i, 0 < p i) :
    Binary src (fun i ↦ .bit (decide ((P i).holds (fun j ↦ (x i j : ℚ) / p i)))) := by
  refine Binary.map seed (arg.pair reply) fun _ h ↦ ?_
  have a := h.fst.snd.fst.matrixVecZ h.snd.snd
  have b := h.fst.snd.snd.fst
  refine (b.len.all (R := fun i j ↦
    (((P i).A *ᵥ x i) j : ℚ) ≤ ((P i).b j : ℚ) * p i) ?_).iff ?_
  · exact fun _ l j ↦ ((a.pull l).entry j).leQ (((b.pull l).entry j).mulQ (h.snd.fst.pull l))
  intro i
  have pp : (0:ℚ) < p i := by exact_mod_cast pos i
  rw [Problem.holds,Pi.le_def]
  apply forall_congr'
  intro j
  rw [← div_le_iff₀ pp]
  simp [mulVec,dotProduct,Finset.sum_div,mul_div_assoc]

theorem flagLP (seed : Binary src (fun _ ↦ Seed.seed true))
    (arg : Binary src (fun i ↦ (P i).input))
    (small : ∀ i, (P i).Small 3) (ray : ∀ i, (P i).noRay) :
    ∃ (tag : Ω → Bool) (p : Ω → ℕ) (x : ∀ i, Fin (n i) → ℤ),
      (∀ i, 0 < p i ∧ (tag i = true ↔ ∃ z, (P i).holds z) ∧
        (tag i = true → (P i).maximizes (fun j ↦ (x i j : ℚ) / p i))) ∧
      Binary src (fun i ↦ .pair (.bit (tag i))
        (.integerVector fun j ↦ 2 * x i j / (p i : ℤ))) := by
  obtain ⟨q,a,e,run⟩ := FiniteLP.optional 3
  obtain ⟨out,code,reply⟩ := subroutine (q := q) (d := a) (e := e) arg arg.sized fun i ↦
    run (P i) (small i) (ray i)
  choose p x pos opt he using reply
  have bit := checkFlag (P := P) (p := p) (x := x) seed arg (actCongr code he) pos
  have word := divide (p := p) (x := x) seed (actCongr code he) pos
  refine ⟨_,p,x,fun i ↦ ⟨pos i,?_,?_⟩,bit.pair word⟩
  · rw [decide_eq_true_eq]
    exact ⟨fun h ↦ ⟨_,h⟩,fun h ↦ (opt i h).1⟩
  rw [decide_eq_true_eq]
  exact fun h ↦ opt i ⟨_,h⟩

end GroupOptimization.GeneralDeltaIP.Terrain.Sorted
