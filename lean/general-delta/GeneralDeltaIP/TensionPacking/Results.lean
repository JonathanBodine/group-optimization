import GeneralDeltaIP.HeightRange.Results
import GeneralDeltaIP.OrderPacking.Results
import GeneralDeltaIP.TensionExtremes.Results
import GeneralDeltaIP.TensionCuts.Results

/-! # Fractional packing for potential differences -/

namespace GroupOptimization.GeneralDeltaIP.Packing

open Finset Gain

theorem heightPacking : HeightPacking := heightPacking_of_range heightRange

variable {V : Type} [Preorder V] {N h : ℕ}
  {tail head : Fin N → V} {F : Finset (Fin N)} {T : Matrix (Fin h) (Fin N) ℤ}

private theorem TensionSystem.increases (s : TensionSystem tail head F T) {x : Fin N → ℤ}
    (word : PositiveWord T F x) :
    ∃ g : V → ℤ, Increases g ∧ ∀ i ∈ F, g (head i) - g (tail i) = x i := by
  obtain ⟨g,mono,eq⟩ := (s.kernel x word.1 word.2.1).mp word.2.2.1
  obtain ⟨i,hi⟩ := Function.ne_iff.mp word.2.2.2
  have mem : i ∈ F := by_contra fun h ↦ hi (word.1 i h)
  have one := (word.2.1 i).resolve_left hi
  refine ⟨g,⟨mono,tail i,head i,s.rises i mem,?_⟩,eq⟩
  have := eq i mem
  omega

theorem tensionPacking : TensionPacking := by
  classical
  intro k
  let b := (k+1)^2 * ((k+1)+1) * (1+1)
  refine ⟨b,by unfold b; positivity,?_⟩
  intro V _ _ N h tail head T F s lim ι _ f w words nn load
  choose g inc eq using fun i ↦ s.increases (words i)
  let occ := fun e : F ↦ ({tail e,head e} : Finset V)
  have cuts : CutLimit occ k := s.cuts lim
  have src := edge_extremes (tail := fun i : F ↦ tail i) (head := fun i : F ↦ head i)
    (fun i ↦ s.rises i i.property) cuts
  have slack : CutLimit occ (k+1) := fun n U up sep ↦ (cuts n U up sep).trans (Nat.le_succ k)
  have cap (e : F) (x : V) (hx : x ∈ occ e) (y : V) (hy : y ∈ occ e) :
      ∑ i, w i * ((g i y : ℝ) - (g i x : ℝ)) ≤ 1 := by
    refine le_trans (sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left ?_ (nn i)) (load e)
    have he := eq i e e.property
    have bit := (words i).2.1 e
    simp only [occ,mem_insert,mem_singleton] at hx hy
    exact_mod_cast (show g i y - g i x ≤ f i e from by
      rcases hx with rfl|rfl <;> rcases hy with rfl|rfl <;> omega)
  have hsum := heightPacking occ (k+1) 1 zero_le_one slack src g w inc nn cap
  simpa only [b,Nat.cast_mul,Nat.cast_add,Nat.cast_one,Nat.cast_pow] using hsum

end GroupOptimization.GeneralDeltaIP.Packing
