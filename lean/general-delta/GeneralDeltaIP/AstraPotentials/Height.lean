import GeneralDeltaChallenges.AstraLimits

/-! # The signed reading graph is unchanged by the derived caps -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Astra.Potentials

open Matrix Polyhedra IP GroupConstrainedIP GroupSFM GroupSFM.Machine
open scoped Classical

open Finset Paper.S6 Paper.S6.Potential FlowPrivate ResiduePatterns Stable Stable.Box
open Stable.Clause (Literal)

variable {n : ℕ}


namespace Limits

variable {A : Limits n} {t : Entries} {x : Vec ℤ n} {i j : Literal (Fin n)} {b : ℤ}


theorem positive (A : Limits n) (t : Entries) : 0 < A.height t := by
  simp only [height]
  omega

theorem height_le_cap (A : Limits n) (t : Entries) : A.height t ≤ A.cap t :=
  Nat.le_mul_of_pos_left _ (Nat.succ_pos _)

theorem singleHeight (t : Entries) (h : A.single i = some b) : |b| ≤ (A.height t : ℤ) := by
  let L := list n
  have a := single_le_sum (f := fun j ↦ ((A.single (L.e j)).getD 0).natAbs)
    (fun _ _ ↦ Nat.zero_le _) (mem_univ (L.e.symm i))
  rw [Equiv.apply_symm_apply,h] at a
  change b.natAbs ≤ _ at a
  simp only [height]
  rw [← Int.natCast_natAbs]
  dsimp [L] at a
  omega

theorem doubleHeight (t : Entries) (h : A.double i j = some b) : |b| ≤ (A.height t : ℤ) := by
  let L := list n
  let g := fun l k ↦ ((A.double (L.e l) (L.e k)).getD 0).natAbs
  have a := single_le_sum (f := g (L.e.symm i))
    (fun _ _ ↦ Nat.zero_le _) (mem_univ (L.e.symm j))
  have d := a.trans (single_le_sum (f := fun l ↦ ∑ k, g l k)
    (fun _ _ ↦ Nat.zero_le _) (mem_univ (L.e.symm i)))
  unfold g at d
  rw [Equiv.apply_symm_apply,Equiv.apply_symm_apply,h] at d
  change b.natAbs ≤ _ at d
  simp only [height]
  rw [← Int.natCast_natAbs]
  dsimp [L] at d
  omega

theorem entryHeight (A : Limits n) (t : Entries) (a : Fin t.m) :
    |t.v a| ≤ (A.height t : ℤ) := by
  have h := single_le_sum (f := fun j ↦ (t.v j).natAbs)
    (fun _ _ ↦ Nat.zero_le _) (mem_univ a)
  rw [← Int.natCast_natAbs]
  simp only [height]
  omega

theorem graph (A : Limits n) (t : Entries) : A.sameGraph t := by
  intro i j
  simp only [edge,system]
  cases h : A.double i j with
  | none => simp
  | some b =>
    have := (abs_le.mp (doubleHeight t h)).2
    have := A.height_le_cap t
    have := A.positive t
    simp only [Option.getD_some,Option.isSome_some]
    exact and_congr_right fun _ ↦ iff_of_true (by omega) trivial

theorem original (ok : holds (A.system t) x) : A.valid x := by
  constructor
  · intro i b e
    have h := ok.1 i
    simp only [system,e,Option.getD_some] at h
    exact h.trans (min_le_left _ _)
  intro i j ne b e
  have h := ok.2 i j ((A.graph t i j).mpr ⟨ne,by simp [e]⟩)
  simpa only [system,e,Option.getD_some] using h

theorem padded (h : A.valid x) (z : ∀ i, |x i| ≤ (A.cap t : ℤ)) : holds (A.system t) x := by
  constructor
  · intro i
    have u : atLit x i ≤ (A.cap t : ℤ) := by
      have := abs_le.mp (z i.1)
      unfold atLit act
      split <;> omega
    simp only [system]
    refine le_min ?_ u
    cases e : A.single i with
    | none => exact u
    | some b => exact h.1 _ _ e
  intro i j e
  obtain ⟨ne,p⟩ := (A.graph t i j).mp e
  simp only [system]
  cases b : A.double i j with
  | none => simp [b] at p
  | some v => exact h.2 _ _ ne v b

end Limits

end GroupOptimization.GeneralDeltaIP.Astra.Potentials
